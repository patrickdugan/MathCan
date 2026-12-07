"""CERT-DYN-11: first-order signed MLP margin with an analytic remainder.

Uses the DYN-10 fused readout and DYN-09 attention enclosure. The new
certificate is conditional on the same ideal-real last-block input box.
No claim about the FP32 backend or earlier recurrent states.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09","cert_dyn_10"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform, part, add, neg
from native_coordinate_rms import paired_margins
from native_fused_readout import ReadoutGrid, self_test as readout_self_test
from guarded_exact_dot import ExactDotMixin, self_test as dot_self_test

POWERS=[None,19,18,17,16,15,14,13]

class TaylorGrid(ExactDotMixin,ReadoutGrid):
    def _absolute(self,x):
        return base.torch.maximum(x[0].abs(),x[1].abs())

    def _point_tensor(self,x):
        return x,x

    def _upper_product(self,a,b):
        assert bool((a>=0).all()) and bool((b>=0).all())
        return self.mul((a,a),(b,b))[1]

    def _dot_row(self,x,w):
        # x: [tokens,features], w: [tokens,objectives,features]
        result=self.matmul(transform(x,lambda z:z.unsqueeze(1)),
            transform(w,lambda z:z.transpose(-1,-2).contiguous()))
        return transform(result,lambda z:z[:,0,:])

    def taylor_bounds(self,h,head,down,gate_up,winners):
        torch=base.torch
        S=self.S
        T,H=h[0].shape
        I=down[0].shape[-1]
        assert down[0].shape==(H,I) and gate_up[0].shape==(2*I,H)
        assert len(winners)==T
        # Midpoint in the integer grid is an exact real point in the box.
        hc=base.floor_div(self._sum_checked(h[0],h[1]),2)
        h0=(hc,hc)
        dh=add(h,neg(h0))
        assert bool(((dh[0]<=0)&(dh[1]>=0)).all())
        G=part(gate_up,(slice(0,I),slice(None)))
        U=part(gate_up,(slice(I,None),slice(None)))
        gt=transform(G,lambda z:z.T.contiguous())
        ut=transform(U,lambda z:z.T.contiguous())
        g0=self.matmul(h0,gt)
        u0=self.matmul(h0,ut)
        dg=self.matmul(dh,gt)
        du=self.matmul(dh,ut)
        gb=add(g0,dg)
        ub=add(u0,du)

        # f(x)=x sigmoid(x), f'=s+x s(1-s).
        sig=(self.sigmoid_at(g0[0])[0],self.sigmoid_at(g0[1])[1])
        one=(torch.full_like(sig[0],S),torch.full_like(sig[0],S))
        f0=self.mul(g0,sig)
        fp=add(sig,self.mul(g0,self.mul(sig,add(one,neg(sig)))))
        a0=self.mul(f0,u0)

        competitors=torch.tensor([[j for j in range(9) if j!=i] for i in winners],dtype=torch.long)
        win=transform(part(head,torch.tensor(winners,dtype=torch.long)),lambda z:z.unsqueeze(1))
        diff=add(win,neg(part(head,competitors)))
        C=self.matmul(diff,down)

        # First-order coefficient is composed all the way back to h:
        # w + C diag(f' u0) G + C diag(f0) U.
        fg=self.mul(fp,u0)
        cg=self.mul(C,transform(fg,lambda z:z.unsqueeze(1)))
        cu=self.mul(C,transform(f0,lambda z:z.unsqueeze(1)))
        gradient=add(diff,add(self.matmul(cg,G),self.matmul(cu,U)))
        constant=add(self._dot_row(h0,diff),self._dot_row(a0,C))
        linear=self._dot_row(dh,gradient)

        # For sigmoid s: |s'|<=1/4 and |s''|<=1/4.
        # Hence |f''(x)|<=1/2+|x|/4, and Taylor remainder
        # |f(g)-f0-fp*dg| <= (1/4+max|g|/8)*|dg|^2.
        # The product f(g)*u contributes fp*dg*du + R*u.
        ga=self._absolute(gb)
        da=self._absolute(dg)
        ua=self._absolute(ub)
        db=self._absolute(du)
        m=self._sum_checked(torch.full_like(ga,S//4),base.ceil_div(ga,8))
        term1=self._upper_product(self._upper_product(self._absolute(fp),da),db)
        term2=self._upper_product(self._upper_product(m,self._upper_product(da,da)),ua)
        per_activation=self._sum_checked(term1,term2)
        ca=self._absolute(C)
        remainder=self._dot_row((per_activation,per_activation),(ca,ca))[1]
        assert bool((remainder>=0).all())
        center_linear=add(constant,linear)
        bounds=add(center_linear,(-remainder,remainder))
        assert bool((bounds[0]<=bounds[1]).all())
        self.taylor_parts=(h0,constant,gradient,remainder)
        self.taylor_stats={
            "constant_width":self.width(constant),
            "linear_width":self.width(linear),
            "maximum_remainder":base.imax(remainder)/S,
            "maximum_gate_deviation":base.imax(da)/S,
            "maximum_up_deviation":base.imax(db)/S,
            "gradient_width":self.width(gradient),
            "taylor_margin_width":self.width(bounds),
            "fast_dots":getattr(self,"fast_dots",0),
            "fast_chunks":getattr(self,"fast_chunks",0),
            "integer_dots":getattr(self,"integer_dots",0)
        }
        return bounds

    def taylor_margins(self,head,down,gate_up,winners):
        bounds=self.taylor_bounds(self.readout_input,head,down,gate_up,winners)
        return [int(row.min()) for row in bounds[0]],self.width(bounds)

def self_test():
    readout_self_test()
    g=TaylorGrid(30); S=g.S
    dot_self_test(g)
    # Zero gate and up weights: exact residual margin independent of h box.
    h=(base.torch.tensor([[S,-S]],dtype=base.torch.int64),
       base.torch.tensor([[2*S,0]],dtype=base.torch.int64))
    head=g.point([[S,0]]+[[0,0]]*8)
    down=g.point([[S],[S]])
    gate=g.point([[0,0],[0,0]])
    lo,hi=g.taylor_bounds(h,head,down,gate,[0])
    assert bool((lo==S).all()) and bool((hi==2*S).all())
    assert g.taylor_stats["maximum_remainder"]==0

    # At a degenerate box, only the directed coefficient/constant intervals
    # remain. The exact gated output is enclosed (FP64 diagnostic).
    h=g.point([[S,S]])
    gate=g.point([[S,0],[0,S]])
    down=g.point([[S],[0]])
    lo,hi=g.taylor_bounds(h,head,down,gate,[0])
    expected=1+float(base.torch.sigmoid(base.torch.tensor(1.,dtype=base.torch.float64)))
    assert int(lo.min())/S<=expected<=int(hi.max())/S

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
    for label,grid in [("fused_readout",ReadoutGrid(30)),("taylor_readout",TaylorGrid(30))]:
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
            taylor=None;taylor_width=None
            if isinstance(grid,TaylorGrid):
                taylor,taylor_width=grid.taylor_margins(weights["head"],weights["down"],weights["gate_up"],winners)
            margins=[]
            for i,w in enumerate(winners):
                m=int(logits[0][i,w])-max(int(logits[1][i,j]) for j in range(9) if j!=w)
                margins.append({"cell":base.CELLS[i],"digit":w+1,
                                "separate_margin_grid":m,"paired_margin_grid":paired[i],
                                "combined_margin_grid":max(m,paired[i]),
                                "pre_rms_margin_grid":pre_rms[i],
                                "fused_margin_grid":None if direct is None else direct[i],
                                "taylor_margin_grid":None if taylor is None else taylor[i],
                                "certified_via_any":max(m,paired[i],pre_rms[i],direct[i] if direct is not None else pre_rms[i],taylor[i] if taylor is not None else pre_rms[i])>0})
            rows.append({"method":label,"status":"completed","separate_certified":sum(v["separate_margin_grid"]>0 for v in margins),
                         "combined_certified":sum(v["combined_margin_grid"]>0 for v in margins),
                         "pre_rms_certified":sum(v["pre_rms_margin_grid"]>0 for v in margins),
                         "any_certified":sum(v["certified_via_any"] for v in margins),
                         "fused_certified":None if direct is None else sum(v>0 for v in direct),
                         "minimum_fused_margin_grid":None if direct is None else min(direct),
                         "fused_margin_interval_width":direct_width,
                         "taylor_certified":None if taylor is None else sum(v>0 for v in taylor),
                         "minimum_taylor_margin_grid":None if taylor is None else min(taylor),
                         "taylor_margin_interval_width":taylor_width,
                         "taylor_stats":getattr(grid,"taylor_stats",None),
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-11-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, signed headwise projection, fused MLP and bounded Taylor margins; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
