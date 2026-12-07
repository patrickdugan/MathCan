"""CERT-DYN-13: sign-aware local SiLU curvature and transported margins.

Retains DYN-12's exact-grid forward enclosure and positive-denominator
surrogate. The new lower and upper Taylor remainder bounds use a signed
interval for each gate's second derivative. All model claims are for
the ideal-real final-block map, conditional on its input box.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09","cert_dyn_10","cert_dyn_11","cert_dyn_12"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform, part, add, neg
from native_coordinate_rms import paired_margins
from native_fused_readout import ReadoutGrid
from native_taylor_readout import TaylorGrid
from native_norm_transport import TransportGrid, self_test as transport_self_test

# 0, 2^-14, 3*2^-15, 2^-13, 3*2^-14, 2^-12, 2^-11, 2^-10.
RADII_GRID=[0,1<<16,3<<15,1<<17,3<<16,1<<18,1<<19,1<<20]

class CurvatureGrid(TransportGrid):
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
        # Signed local SiLU curvature on the entire gate interval.
        # f''=s(1-s)*(2+g*(1-2*s)). The bracket term g*(1-2*s)<=0.
        # Globally |f''|<=1/2: s'<=exp(-|g|), |g| exp(-|g|)<=1/2.
        sb=(self.sigmoid_at(gb[0])[0],self.sigmoid_at(gb[1])[1])
        half=torch.full_like(sb[0],S//2)
        quarter=torch.full_like(sb[0],S//4)
        sc=add(sb,(-half,-half))
        amin=torch.where((sc[0]<=0)&(sc[1]>=0),0,torch.minimum(sc[0].abs(),sc[1].abs()))
        amax=self._absolute(sc)
        sqlo=self.mul((amin,amin),(amin,amin))[0]
        sqhi=self.mul((amax,amax),(amax,amax))[1]
        factor=(torch.maximum(quarter-sqhi,torch.zeros_like(quarter)),
                torch.minimum(quarter-sqlo,quarter))
        bracket_term=self.mul(gb,add(one,neg(add(sb,sb))))
        bracket_term=(bracket_term[0],torch.minimum(bracket_term[1],torch.zeros_like(bracket_term[1])))
        two=torch.full_like(sb[0],2*S)
        curv=self.mul(factor,add((two,two),bracket_term))
        curv=(torch.maximum(curv[0],-half),torch.minimum(curv[1],half))
        assert bool((factor[0]<=factor[1]).all()) and bool((bracket_term[0]<=bracket_term[1]).all())
        assert bool((curv[0]<=curv[1]).all())
        da2=self._upper_product(da,da)
        scalar_R=self.mul(self.divide_int(curv,2),(torch.zeros_like(da2),da2))
        product_R=add(self.mul(self.mul(fp,dg),du),self.mul(scalar_R,ub))
        signed=self._dot_row(product_R,C)
        lower=torch.maximum(-remainder,signed[0])
        upper=torch.minimum(remainder,signed[1])
        assert bool((lower<=upper).all())
        self.signed_rem=(lower,upper)
        self.curvature_stats={
            "objectives":lower.numel(),
            "lower_remainder_improvements":int((lower>-remainder).sum()),
            "upper_remainder_improvements":int((upper<remainder).sum()),
            "maximum_baseline_remainder":base.imax(remainder)/S,
            "maximum_signed_remainder_width":self.width(self.signed_rem),
            "minimum_signed_remainder":int(lower.min())/S,
            "maximum_signed_remainder":int(upper.max())/S,
            "nonnegative_curvature_gates":int((curv[0]>=0).sum()),
            "nonpositive_curvature_gates":int((curv[1]<=0).sum()),
            "gate_intervals":curv[0].numel()
        }
        center_linear=add(constant,linear)
        bounds=add(center_linear,self.signed_rem)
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


    def transported_bounds(self):
        torch=base.torch
        h0,constant,gradient,mlp_rem=self.taylor_parts
        # M(h) >= b + g h, where b is a checked grid lower bound
        # on M(h0) - g h0 + signed lower remainder. Multiplication by sigma(y)>0
        # preserves the sign needed for digit ordering.
        offset=add(add(constant,neg(self._dot_row(h0,gradient))),
                   (self.signed_rem[0],self.signed_rem[0]))[0]
        b=(offset,offset)
        y0,dy,sigma,grad_sigma,norm_rem=self.norm_components(self.pre_rms_attention)
        center=add(self.mul(b,sigma),self._dot_row(y0,gradient))
        coeff=add(gradient,self.mul(transform(b,lambda x:x.unsqueeze(-1)),
                                    transform(grad_sigma,lambda x:x.unsqueeze(1))))
        ordinary=self._dot_row(dy,coeff)
        p,v,out=self.attention_parts
        # y = x_selected + attention, and the objective is coeff*(y-y0).
        residual=self._dot_row(add(self.input_selected,neg(y0)),coeff)
        fused=add(residual,self.attention_objectives(coeff,p,v,out))
        lower=torch.maximum(ordinary[0],fused[0])
        upper=torch.minimum(ordinary[1],fused[1])
        if bool((lower>upper).any()):
            raise ArithmeticError("transported linear enclosure disjoint")
        linear=(lower,upper)
        norm_error=self.mul(b,(torch.zeros_like(norm_rem),norm_rem))
        surrogate=add(add(center,linear),norm_error)
        assert bool((surrogate[0]<=surrogate[1]).all())
        self.transport_stats={
            "ordinary_linear_width":self.width(ordinary),
            "fused_linear_width":self.width(fused),
            "intersection_linear_width":self.width(linear),
            "strictly_tighter_linear_objectives":int(((upper-lower)<(ordinary[1]-ordinary[0])).sum()),
            "minimum_center_denominator":int(sigma[0].min())/self.S,
            "maximum_norm_remainder":base.imax(norm_rem)/self.S,
            "maximum_mlp_remainder":base.imax(mlp_rem)/self.S,
            "surrogate_width":self.width(surrogate),
            "fast_dots":getattr(self,"fast_dots",0),
            "fast_chunks":getattr(self,"fast_chunks",0),
            "integer_dots":getattr(self,"integer_dots",0)
        }
        # This is a bound on a lower surrogate of sigma(y)*M(h), not
        # an upper/lower enclosure of M itself. Only its lower sign is used.
        return surrogate



def self_test():
    transport_self_test()
    g=CurvatureGrid(30);S=g.S
    torch=base.torch
    # A zero gate leaves a purely linear residual; signed remainder must
    # collapse exactly to zero and preserve the previous margin enclosure.
    h=(torch.tensor([[S,-S]],dtype=torch.int64),
       torch.tensor([[2*S,0]],dtype=torch.int64))
    head=g.point([[S,0]]+[[0,0]]*8)
    down=g.point([[S],[S]])
    gate=g.point([[0,0],[0,0]])
    lo,hi=g.taylor_bounds(h,head,down,gate,[0])
    assert bool((lo==S).all()) and bool((hi==2*S).all())
    assert bool((g.signed_rem[0]==0).all()) and bool((g.signed_rem[1]==0).all())
    # Native-form nonzero gate over a small box: sample in FP64 only as
    # a diagnostic of the integer enclosure, not its soundness proof.
    h=(torch.tensor([[S//2,S//2]],dtype=torch.int64),
       torch.tensor([[S, S]],dtype=torch.int64))
    gate=g.point([[S,0],[0,S]])
    down=g.point([[S],[0]])
    lo,hi=g.taylor_bounds(h,head,down,gate,[0])
    for x in (0.5,0.75,1.0):
        for y in (0.5,0.75,1.0):
            expected=x+x*float(torch.sigmoid(torch.tensor(x,dtype=torch.float64)))*y
            assert int(lo.min())/S<=expected<=int(hi.max())/S

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(len(RADII_GRID)),required=True)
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
    r=RADII_GRID[args.arm]
    rows=[]
    for label,grid in [("transported_readout",TransportGrid(30)),("signed_curvature",CurvatureGrid(30))]:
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
            transported=None;transported_width=None
            if isinstance(grid,TransportGrid):
                transported,transported_width=grid.transported_margins()
            margins=[]
            for i,w in enumerate(winners):
                m=int(logits[0][i,w])-max(int(logits[1][i,j]) for j in range(9) if j!=w)
                margins.append({"cell":base.CELLS[i],"digit":w+1,
                                "separate_margin_grid":m,"paired_margin_grid":paired[i],
                                "combined_margin_grid":max(m,paired[i]),
                                "pre_rms_margin_grid":pre_rms[i],
                                "fused_margin_grid":None if direct is None else direct[i],
                                "taylor_margin_grid":None if taylor is None else taylor[i],
                                "transported_surrogate_lower_grid":None if transported is None else transported[i],
                                "certified_via_any":max(m,paired[i],pre_rms[i],direct[i] if direct is not None else pre_rms[i],taylor[i] if taylor is not None else pre_rms[i],transported[i] if transported is not None else pre_rms[i])>0})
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
                         "transported_certified":None if transported is None else sum(v>0 for v in transported),
                         "minimum_transported_surrogate_lower_grid":None if transported is None else min(transported),
                         "transported_surrogate_width":transported_width,
                         "transport_stats":getattr(grid,"transport_stats",None),
                         "curvature_stats":getattr(grid,"curvature_stats",None),
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-13-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, signed headwise projection, fused MLP, Taylor margins and positive-denominator transport and signed local curvature; guarded binary64 integer-exact dot backend; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
