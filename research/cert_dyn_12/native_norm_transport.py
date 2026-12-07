"""CERT-DYN-12: positive-denominator transport of signed Taylor margins.

The new lower-bound surrogate carries the DYN-11 first-order objective
through the first RMSNorm and signed attention projection. Every step
uses outward grid arithmetic; guarded binary64 integer-exact contractions
inherit the DYN-11 numerical backend contract.
"""
import argparse
import json
import math
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09","cert_dyn_10","cert_dyn_11"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform, part, add, neg
from native_coordinate_rms import paired_margins
from native_fused_readout import ReadoutGrid
from native_taylor_readout import TaylorGrid, self_test as taylor_self_test

POWERS=[None,18,17,16,15,14,13,12]

def sqrt_ratio(num,den):
    if num<0 or den<=0:
        raise ValueError("sqrt ratio")
    q=math.isqrt(num//den)
    return q,q+int(q*q*den<num)

class TransportGrid(TaylorGrid):
    def block(self,x,weights,cos,sin,selected):
        self.input_selected=part(x,(selected,slice(None)))
        original=self.rms
        captures=[]
        def capture(a):
            captures.append(a)
            return original(a)
        self.rms=capture
        try:
            result=super().block(x,weights,cos,sin,selected)
        finally:
            self.rms=original
        assert len(captures)==2
        self.pre_rms_attention=captures[0]
        return result

    def project_attention(self,p,v,out):
        self.attention_parts=(p,v,out)
        return super().project_attention(p,v,out)

    def norm_components(self,y):
        torch=base.torch
        S=self.S
        T,d=y[0].shape
        yc=base.floor_div(self._sum_checked(y[0],y[1]),2)
        y0=(yc,yc)
        dy=add(y,neg(y0))
        rad=self._absolute(dy)
        sigma_lo=[];sigma_hi=[];grad_lo=[];grad_hi=[];rem=[]
        for row,rr in zip(yc.tolist(),rad.tolist(),strict=True):
            # sigma0 = sqrt(sum y0^2/d + 1/100000), in grid units.
            n=100000*sum(v*v for v in row)+d*S*S
            l,u=sqrt_ratio(n,100000*d)
            if l<=0:
                raise ArithmeticError("nonpositive denominator lower bound")
            sigma_lo.append(l);sigma_hi.append(u)
            # derivative y0_i/(d*sigma0). Preserve sign when dividing.
            gl=[];gu=[]
            for x in row:
                q=x*S
                lowden=d*(u if x>=0 else l)
                upden=d*(l if x>=0 else u)
                gl.append(q//lowden)
                gu.append(-(-q//upden))
            grad_lo.append(gl);grad_hi.append(gu)
            # 0 <= R <= ||dy||²/(2*d*sigma0), upward-rounded.
            num=sum(v*v for v in rr)
            den=2*d*l
            rem.append((num+den-1)//den)
        def tensor(v):
            return torch.tensor(v,dtype=torch.int64)
        sigma=(tensor(sigma_lo).reshape(T,1),tensor(sigma_hi).reshape(T,1))
        grad=(tensor(grad_lo),tensor(grad_hi))
        remainder=tensor(rem).reshape(T,1)
        return y0,dy,sigma,grad,remainder

    def attention_objectives(self,coeff,p,v,out):
        """Bound each query's signed objective, with its own head projection."""
        H,Q,K=p[0].shape
        D=v[0].shape[-1]
        O=coeff[0].shape[1]
        assert v[0].shape==(H,K,D)
        assert coeff[0].shape==(Q,O,out[0].shape[1])
        assert out[0].shape[0]==H*D
        # out is stored [head*D,hidden] in this interface.
        c=self.matmul(coeff,transform(out,lambda x:x.T.contiguous()))
        c=transform(c,lambda x:x.reshape(Q,O,H,D).permute(2,0,3,1).contiguous())
        vals=self.matmul(transform(v,lambda x:x.unsqueeze(1)),c)
        assert vals[0].shape==(H,Q,K,O)
        # Reinterpret each head/query pair as its own simplex batch.
        pp=transform(p,lambda x:x.reshape(H*Q,1,K))
        vv=transform(vals,lambda x:x.reshape(H*Q,K,O))
        lo=self._extreme(pp,vv[0],False).reshape(H,Q,O)
        hi=self._extreme(pp,vv[1],True).reshape(H,Q,O)
        if H*max(base.imax(lo.abs()),base.imax(hi.abs()))>=base.LIMIT:
            raise OverflowError("objective head sum")
        return lo.sum(dim=0),hi.sum(dim=0)

    def transported_bounds(self):
        torch=base.torch
        h0,constant,gradient,mlp_rem=self.taylor_parts
        # M(h) >= b + g h, where b is a checked grid lower bound
        # on M(h0) - g h0 - R_mlp. Multiplication by sigma(y)>0
        # preserves the sign needed for digit ordering.
        offset=add(add(constant,neg(self._dot_row(h0,gradient))),
                   (-mlp_rem,-mlp_rem))[0]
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

    def transported_margins(self):
        bounds=self.transported_bounds()
        return [int(row.min()) for row in bounds[0]],self.width(bounds)

def self_test():
    taylor_self_test()
    torch=base.torch
    g=TransportGrid(30);S=g.S
    y=g.point([[3*S,4*S]])
    y0,dy,sigma,grad,rem=g.norm_components(y)
    assert bool((dy[0]==0).all()) and bool((dy[1]==0).all())
    assert int(rem.item())==0
    n=100000*(9+16)*S*S+2*S*S
    d=200000
    l=int(sigma[0].item());u=int(sigma[1].item())
    assert l*l*d<=n<=u*u*d and u-l<=1
    # Shared signed cancellation across each head's value coordinates,
    # with different objective rows for different queries.
    p=(torch.tensor([[[S//4,S//4],[S//4,S//4]]],dtype=torch.int64),
       torch.tensor([[[3*S//4,3*S//4],[3*S//4,3*S//4]]],dtype=torch.int64))
    v=g.point([[[-3*S,-3*S],[5*S,5*S]]])
    out=g.point([[S,0],[0,S]])
    coeff=g.point([[[S,-S]], [[-S,S]]])
    lo,hi=g.attention_objectives(coeff,p,v,out)
    assert tuple(lo.shape)==(2,1)
    assert bool((lo==0).all()) and bool((hi==0).all())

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
    for label,grid in [("taylor_readout",TaylorGrid(30)),("transported_readout",TransportGrid(30))]:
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
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-12-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, signed headwise projection, fused MLP, Taylor margins and positive-denominator transport; guarded binary64 integer-exact dot backend; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
