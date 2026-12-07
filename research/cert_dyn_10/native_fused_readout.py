"""CERT-DYN-10: direct signed digit margin through the final MLP.

The final bias-free head shares the strictly positive final RMS scale.
Fuse each signed head difference through the down projection before
enclosing activation uncertainty. All results are conditional ideal-real
block-local certificates, not a floating-point execution proof.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform, part, add
from native_coordinate_rms import paired_margins
from native_projected_simplex import FusedGrid, self_test as projected_self_test

POWERS=[None,21,20,19,18,17,16,14]

class ReadoutGrid(FusedGrid):
    def block(self,x,weights,cos,sin,selected):
        self.readout_input=None
        self.readout_activation=None
        # Capture the inputs of the native block's two final linear paths
        # without duplicating its attention/RMS/MLP implementation.
        saved=self.matmul
        calls=[]
        def observe(a,b):
            calls.append((a,b))
            return saved(a,b)
        self.matmul=observe
        try:
            result=super().block(x,weights,cos,sin,selected)
        finally:
            self.matmul=saved
        # Last four ordinary products: gate_up, down, digit head, with
        # gate/up multiplication and RMS in between. Last three matmuls
        # are gate_up, down, and head.
        assert len(calls)>=3
        h,gu=calls[-3]
        activation,down=calls[-2]
        assert h[0].shape[-1]==512 and gu[0].shape==(512,3072)
        assert activation[0].shape[-1]==1536 and down[0].shape==(1536,512)
        self.readout_input=h
        self.readout_activation=activation
        return result

    def fused_bounds(self,h,a,head,down,winners):
        torch=base.torch
        # head [9,hidden], down [hidden,intermediate].
        competitors=torch.tensor([[j for j in range(9) if j!=i] for i in winners],dtype=torch.long)
        win=transform(part(head,torch.tensor(winners,dtype=torch.long)),lambda v:v.unsqueeze(1))
        lose=part(head,competitors)
        diff=add(win,base.neg(lose)) # [token,8,hidden]
        coeff=self.matmul(diff,down) # [token,8,intermediate]
        residual=self.matmul(transform(h,lambda v:v.unsqueeze(1)),transform(diff,lambda v:v.transpose(-1,-2).contiguous()))
        activation=self.matmul(transform(a,lambda v:v.unsqueeze(1)),transform(coeff,lambda v:v.transpose(-1,-2).contiguous()))
        total=add(residual,activation)
        # Keep interval endpoints for all competing labels, not just min.
        return transform(total,lambda v:v[:,0,:])

    def fused_margins(self,head,down,winners):
        bounds=self.fused_bounds(self.readout_input,self.readout_activation,head,down,winners)
        return [int(r.min()) for r in bounds[0]],self.width(bounds)

def self_test():
    projected_self_test()
    g=ReadoutGrid(30);S=g.S
    # Opposite head coefficients cancel a shared activation exactly.
    h=g.point([[0,0]])
    a=(base.torch.tensor([[-S]],dtype=base.torch.int64),base.torch.tensor([[S]],dtype=base.torch.int64))
    head=g.point([[S,-S]]+[[0,0]]*8)
    down=g.point([[S],[S]])
    result=g.fused_bounds(h,a,head,down,[0])
    assert bool((result[0]==0).all()) and bool((result[1]==0).all())
    # Noncancelling residual plus shared activation.
    h=g.point([[2*S,S]])
    a=g.point([[3*S]])
    down=g.point([[2*S],[S]])
    result=g.fused_bounds(h,a,head,down,[0])
    assert bool((result[0]==4*S).all()) and bool((result[1]==4*S).all())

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
    for label,grid in [("projected_simplex",FusedGrid(30)),("fused_readout",ReadoutGrid(30))]:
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
            direct=None;direct_width=None
            if isinstance(grid,ReadoutGrid):
                direct,direct_width=grid.fused_margins(weights["head"],weights["down"],winners)
            margins=[]
            for i,w in enumerate(winners):
                m=int(logits[0][i,w])-max(int(logits[1][i,j]) for j in range(9) if j!=w)
                margins.append({"cell":base.CELLS[i],"digit":w+1,
                                "separate_margin_grid":m,"paired_margin_grid":paired[i],
                                "combined_margin_grid":max(m,paired[i]),
                                "pre_rms_margin_grid":pre_rms[i],
                                "fused_margin_grid":None if direct is None else direct[i],
                                "certified_via_any":max(m,paired[i],pre_rms[i],direct[i] if direct is not None else pre_rms[i])>0})
            rows.append({"method":label,"status":"completed","separate_certified":sum(v["separate_margin_grid"]>0 for v in margins),
                         "combined_certified":sum(v["combined_margin_grid"]>0 for v in margins),
                         "pre_rms_certified":sum(v["pre_rms_margin_grid"]>0 for v in margins),
                         "any_certified":sum(v["certified_via_any"] for v in margins),
                         "fused_certified":None if direct is None else sum(v>0 for v in direct),
                         "minimum_fused_margin_grid":None if direct is None else min(direct),
                         "fused_margin_interval_width":direct_width,
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-10-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, signed headwise projection and fused MLP/readout margins; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
