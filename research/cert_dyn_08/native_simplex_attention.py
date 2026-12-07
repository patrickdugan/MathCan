"""CERT-DYN-08: probability-simplex attention and direct digit margins.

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

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"cert_num_02_dyn_01"))
import native_interval_block as base
from native_interval_block import transform, part, add
from native_coordinate_rms import CoordinateGrid, paired_margins, self_test as rms_self_test

# Each arm uses the same positive or zero coordinate radius for both methods.
POWERS=[None,22,21,20,19,18,16,14]

class SimplexGrid(CoordinateGrid):
    """Box-constrained probability simplex; exact integer greedy allocation."""
    def _weighted_sum(self,p,v,upper):
        torch=base.torch
        S=self.S
        B=1<<(self.bits//2)
        if B*B!=S:
            raise ValueError("even grid bits required")
        high=base.floor_div(v,B)
        low=v-high*B
        if base.imax(high.abs())*S>=base.LIMIT or (B-1)*S>=base.LIMIT:
            raise OverflowError("simplex limb accumulator")
        # p>=0, sum(p)=S. Thus every signed partial sum is bounded
        # by S*max(abs(high)) (and likewise for the low limbs).
        ph=(p*high).sum(dim=-1)
        pl=(p*low).sum(dim=-1)
        hq=base.floor_div(ph,B);hr=ph-hq*B
        lq=base.floor_div(pl,S);lr=pl-lq*S
        rem=hr*B+lr
        out=self._sum_checked(hq,lq,base.floor_div(rem,S))
        if upper:
            out=self._sum_checked(out,(rem%S!=0).to(torch.int64))
        return out

    def _extreme(self,p,v,upper):
        torch=base.torch
        S=self.S
        H,Q,T=p[0].shape
        assert v.shape[:2]==(H,T)
        D=v.shape[-1]
        if T*S>=base.LIMIT:
            raise OverflowError("probability sum")
        if not bool(((p[0]>=0)&(p[0]<=p[1])&(p[1]<=S)).all()):
            raise ValueError("probability box")
        if bool((p[0].sum(-1)>S).any()) or bool((p[1].sum(-1)<S).any()):
            raise ValueError("infeasible probability simplex")
        vals=v.transpose(-1,-2).contiguous()
        order=torch.argsort(vals,dim=-1,descending=upper,stable=True)
        sorted_v=vals.gather(-1,order)[:,None].expand(H,Q,D,T)
        order=order[:,None].expand(H,Q,D,T)
        lo=p[0][:,:,None,:].expand(H,Q,D,T).gather(-1,order)
        hi=p[1][:,:,None,:].expand(H,Q,D,T).gather(-1,order)
        cap=hi-lo
        rem=S-lo.sum(-1,keepdim=True)
        before=cap.cumsum(-1)-cap
        take=torch.minimum(cap,(rem-before).clamp_min(0))
        alloc=lo+take
        if not bool(((alloc>=lo)&(alloc<=hi)).all()) or not bool((alloc.sum(-1)==S).all()):
            raise ArithmeticError("invalid simplex allocation")
        # Exact dual optimality witness: entries strictly better than the
        # cutoff must be full, and strictly worse must be at their floor.
        # Ties may take any feasible amount. This proves the continuous LP
        # optimum, not only the discrete allocation optimum.
        ids=torch.arange(T,dtype=torch.int64)
        cutoff_idx=torch.where(take>0,ids,0).max(-1,keepdim=True).values
        cutoff=sorted_v.gather(-1,cutoff_idx)
        better=(sorted_v>cutoff) if upper else (sorted_v<cutoff)
        worse=(sorted_v<cutoff) if upper else (sorted_v>cutoff)
        if bool((better&(alloc!=hi)).any()) or bool((worse&(alloc!=lo)).any()):
            raise ArithmeticError("simplex dual witness failed")
        return self._weighted_sum(alloc,sorted_v,upper)

    def simplex_values(self,p,v):
        if bool((v[0]>v[1]).any()):
            raise ValueError("inverted value interval")
        ordinary=self.matmul(p,v)
        lo=self._extreme(p,v[0],False)
        hi=self._extreme(p,v[1],True)
        if not bool(((lo<=hi)&(lo>=ordinary[0])&(hi<=ordinary[1])).all()):
            raise ArithmeticError("simplex interval not nested")
        self.simplex_stats={"ordinary_attention_width":self.width(ordinary),
                            "simplex_attention_width":self.width((lo,hi)),
                            "strictly_tighter_coordinates":int(((hi-lo)<(ordinary[1]-ordinary[0])).sum()),
                            "coordinates":lo.numel()}
        return lo,hi

    def block(self,x,weights,cos,sin,selected):
        # x=[tokens,512], source weights in [out,in] order.
        w={k:transform(v,lambda z:z.T.contiguous()) for k,v in weights.items()}
        raw=self.matmul(x,w["qkv"])
        T,H,D=x[0].shape[0],8,64
        q,k,v=[transform(part(raw,(slice(None),slice(i*512,(i+1)*512))),
                lambda z:z.reshape(T,H,D).transpose(0,1).contiguous()) for i in range(3)]
        q=self.rope(q,cos,sin)
        k=self.rope(k,cos,sin)
        q=part(q,(slice(None),selected,slice(None)))
        score=self.divide_int(self.matmul(q,transform(k,lambda z:z.transpose(-1,-2).contiguous())),8)
        prob=self.softmax(score)
        value=self.simplex_values(prob,v)
        value=transform(value,lambda z:z.transpose(0,1).reshape(len(selected),512).contiguous())
        attention=self.matmul(value,w["out"])
        h=self.rms(add(part(x,(selected,slice(None))),attention))
        gu=self.matmul(h,w["gate_up"])
        g=part(gu,(slice(None),slice(0,1536)))
        u=part(gu,(slice(None),slice(1536,None)))
        product=self.mul(self.silu(g),u)
        mlp=self.matmul(product,w["down"])
        result=self.rms(add(h,mlp))
        logits=self.matmul(result,w["head"])
        return result,logits,{"qkv":self.width(raw),"scores":self.width(score),
            "probabilities":self.width(prob),"attention_value":self.width(value),
            "post_attention_rms":self.width(h),"gate_up":self.width(gu),
            "silu_product":self.width(product),"post_mlp_rms":self.width(result),
            "digit_logits":self.width(logits)}


def self_test():
    rms_self_test()
    torch=base.torch
    g=SimplexGrid(30);S=g.S
    p=(torch.tensor([[[S//4,S//4]]],dtype=torch.int64),
       torch.tensor([[[3*S//4,3*S//4]]],dtype=torch.int64))
    v=g.point([[[-3*S],[S]]])
    lo,hi=g.simplex_values(p,v)
    assert int(lo.item())==-2*S and int(hi.item())==0
    v=g.point([[[7*S],[7*S]]])
    lo,hi=g.simplex_values(p,v)
    assert int(lo.item())==7*S==int(hi.item())
    p=(torch.tensor([[[S,S]]],dtype=torch.int64),torch.tensor([[[S,S]]],dtype=torch.int64))
    try:
        g.simplex_values(p,v)
    except ValueError:
        pass
    else:
        raise AssertionError("infeasible simplex accepted")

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
    for label,grid in [("coordinate_rms",CoordinateGrid(30)),("simplex_attention",SimplexGrid(30))]:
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
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-08-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box and exact probability normalization; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
