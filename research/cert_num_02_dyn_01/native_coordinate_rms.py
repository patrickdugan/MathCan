"""CERT-DYN-07: dependency-aware RMSNorm and paired logit margins.

Same native checkpoint, source, board, block and eight output cells as DYN-06.
All output claims apply to ideal real operations with exact decoded FP32
weights and stored RoPE, conditional on the last-block input box.
"""
import argparse
import json
import math
import resource
import sys
import time
from pathlib import Path

import native_interval_block as base

# Each arm uses the same positive or zero coordinate radius for both methods.
POWERS=[None,24,22,20,18,16]

class CoordinateGrid(base.Grid):
    def rms(self,a):
        torch=base.torch
        S=self.S
        d=a[0].shape[-1]
        out_l=[];out_u=[]
        lows=a[0].reshape(-1,d).tolist()
        highs=a[1].reshape(-1,d).tolist()
        for low,high in zip(lows,highs,strict=True):
            if any(x>y for x,y in zip(low,high,strict=True)):
                raise ValueError("inverted input interval")
            squares_min=[0 if x<=0<=y else min(x*x,y*y) for x,y in zip(low,high,strict=True)]
            squares_max=[max(x*x,y*y) for x,y in zip(low,high,strict=True)]
            total_min=sum(squares_min);total_max=sum(squares_max)
            def endpoint(x,other,upper):
                numerator=d*x*x*S*S*100000
                denominator=100000*(x*x+other)+d*S*S
                q=math.isqrt(numerator//denominator)
                ceiling=q+int(q*q*denominator<numerator)
                if x<0:
                    return -q if upper else -ceiling
                return ceiling if upper else q
            for i,(x,y) in enumerate(zip(low,high,strict=True)):
                # x/sqrt(x^2+C) increases in x for C>0.
                # Its dependence on C reverses for negative x.
                lower=endpoint(x,total_min-squares_min[i] if x<0 else total_max-squares_max[i],False)
                upper=endpoint(y,total_min-squares_min[i] if y>0 else total_max-squares_max[i],True)
                assert lower<=upper
                out_l.append(lower);out_u.append(upper)
        shape=a[0].shape
        return (torch.tensor(out_l,dtype=torch.int64).reshape(shape),
                torch.tensor(out_u,dtype=torch.int64).reshape(shape))

def paired_margins(grid,z,w,winners):
    """Directly enclose (W_w-W_j) dot z for each competitor.

    Head weight intervals are in [digit, hidden] order. No independence
    between competing logit intervals is assumed in this paired bound.
    """
    torch=base.torch
    competitors=[[j for j in range(9) if j!=i] for i in winners]
    win=base.transform(base.part(w,torch.tensor(winners,dtype=torch.long)),lambda v:v.unsqueeze(1))
    lose=base.part(w,torch.tensor(competitors,dtype=torch.long))
    diff=base.add(win,base.neg(lose))
    diff=base.transform(diff,lambda x:x.transpose(-1,-2).contiguous())
    direct=grid.matmul(base.transform(z,lambda v:v.unsqueeze(1)),diff)
    return [int(row.min()) for row in direct[0][:,0,:]]

def self_test():
    torch=base.torch
    g=CoordinateGrid(30)
    S=g.S
    a=(torch.tensor([[-2*S,0,S],[-S,-S,-S]],dtype=torch.int64),
       torch.tensor([[S,0,3*S],[S,S,S]],dtype=torch.int64))
    b=g.rms(a)
    coarse=base.Grid(30).rms(a)
    assert bool(((b[0]>=coarse[0])&(b[1]<=coarse[1])).all())
    assert bool((b[0]<b[1]).any())
    assert int(b[0][0,1])==0==int(b[1][0,1])
    # Same scalar value on both outputs; paired margin exactly zero.
    h=g.point([[S,2*S]])
    w=g.point([[S,0]]*9)
    assert paired_margins(g,h,w,[0])==[0]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(len(POWERS)),required=True)
    args=ap.parse_args()
    import torch
    base.torch=torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    self_test()
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody mismatch")
    sys.path.insert(0,str(args.source_root.resolve()))
    from torch.nn.attention import sdpa_kernel,SDPBackend
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM,encode_questions
    model=PureSudokuTRM.from_state_dict(torch.load(args.checkpoint,map_location="cpu",weights_only=True),
        dtype=torch.float32).eval()
    model.requires_grad_(False)
    model.h_cycles=1
    captured={}
    block=model.layers[-1]
    def pre(_module,inputs):
        captured["input"]=inputs[0].detach().clone()
    def post(_module,inputs,output):
        captured["output"]=output.detach().clone()
    h1=block.register_forward_pre_hook(pre);h2=block.register_forward_hook(post)
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        try:
            zh,zl=model.init_states(1)
            emb=model.encode_inputs(encode_questions([base.BOARD],"cpu"))
            zh,zl=model.act_step(zh,zl,emb)
        finally:
            h1.remove();h2.remove()
        assert torch.equal(zh,captured["output"])
        selected=[model.puzzle_emb_len+i for i in base.CELLS]
        x=captured["input"][0]
        native_h=zh[0,selected]
        native_logits=model.digit_logits(zh)[0,base.CELLS]
        winners=native_logits.argmax(dim=-1).tolist()
    source_weights={"qkv":block.qkv_proj.weight,"out":block.o_proj.weight,
        "gate_up":block.gate_up_proj.weight,"down":block.down_proj.weight,
        "head":model.lm_head.weight[2:11]}
    assert tuple(x.shape)==(97,512)
    assert model.lm_head.bias is None
    S=1<<30
    p=POWERS[args.arm]
    r=0 if p is None else 1<<(30-p)
    rows=[]
    for label,grid in [("ordinary_rms",base.Grid(30)),("coordinate_rms",CoordinateGrid(30))]:
        start=time.monotonic()
        try:
            weights={k:grid.ingress(v) for k,v in source_weights.items()}
            co=grid.ingress(model.cos.unsqueeze(0));si=grid.ingress(model.sin.unsqueeze(0))
            last_rms=[]
            original_rms=grid.rms
            def capture_rms(a):
                last_rms.append(a)
                return original_rms(a)
            grid.rms=capture_rms
            z,logits,widths=grid.block(grid.ingress(x,r),weights,co,si,selected)
            assert len(last_rms)==2
            assert all(bool((v[0]<=v[1]).all()) for v in (z,logits))
            paired=paired_margins(grid,z,weights["head"],winners)
            # The last RMS normalization multiplies every head logit at a
            # given token by the same strictly positive real factor.
            pre_rms=paired_margins(grid,last_rms[-1],weights["head"],winners)
            margins=[]
            for i,w in enumerate(winners):
                m=int(logits[0][i,w])-max(int(logits[1][i,j]) for j in range(9) if j!=w)
                margins.append({"cell":base.CELLS[i],"digit":w+1,
                                "separate_margin_grid":m,"paired_margin_grid":paired[i],
                                "combined_margin_grid":max(m,paired[i]),
                                "pre_rms_margin_grid":pre_rms[i],
                                "certified_via_any":max(m,paired[i],pre_rms[i])>0})
            rows.append({"method":label,"status":"completed","separate_certified":sum(v["separate_margin_grid"]>0 for v in margins),
                         "combined_certified":sum(v["combined_margin_grid"]>0 for v in margins),
                         "pre_rms_certified":sum(v["pre_rms_margin_grid"]>0 for v in margins),
                         "any_certified":sum(v["certified_via_any"] for v in margins),
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-07-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
