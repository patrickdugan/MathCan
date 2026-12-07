"""CERT-DYN-15: common softmax denominator and fused value-map bounds.

The underlying certificate is conditional on an ideal-real final block
input box. All fractional extrema use Python arbitrary-precision
integer comparisons, with the same directed fixed-point grid as DYN-14.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09","cert_dyn_10","cert_dyn_11","cert_dyn_12","cert_dyn_13","cert_dyn_14"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform, part, add, neg
from native_coordinate_rms import paired_margins
from native_fused_readout import ReadoutGrid
from native_taylor_readout import TaylorGrid
from native_norm_transport import TransportGrid
from native_joint_quadratic import QuadraticGrid, self_test as quadratic_self_test

# 0, 2^-13, 5*2^-15, 3*2^-14, 7*2^-15, 2^-12, 3*2^-13, 2^-11.
RADII_GRID=[0,1<<17,5<<15,3<<16,7<<15,1<<18,3<<17,1<<19]

def ratio_endpoint(lo,hi,v,upper):
    """Exact integer-grid extremum over nonnegative interval masses.

    The denominator must be positive for an admitted point; zero-mass
    corners are excluded. A threshold sweep finds an attaining corner.
    The signed residual certificate is checked independently at the
    outward rounded result, using arbitrary-precision integers.
    """
    if len(lo)==0 or len(lo)!=len(hi) or len(lo)!=len(v):
        raise ValueError("ratio shape")
    if any(a<0 or a>b for a,b in zip(lo,hi,strict=True)) or sum(hi)<=0:
        raise ValueError("invalid mass intervals")
    order=sorted(range(len(v)),key=lambda i:v[i],reverse=upper)
    d=sum(lo)
    n=sum(a*x for a,x in zip(lo,v,strict=True))
    best=None
    def consider(n,d,best):
        if d<=0:
            return best
        if best is None:
            return n,d
        z=n*best[1]-best[0]*d
        return (n,d) if (z>0 if upper else z<0) else best
    best=consider(n,d,best)
    for i in order:
        a=hi[i]-lo[i]
        d+=a;n+=a*v[i]
        best=consider(n,d,best)
    if best is None:
        raise ArithmeticError("no positive mass candidate")
    t=-(-best[0]//best[1]) if upper else best[0]//best[1]
    dual=sum((max if upper else min)(a*(x-t),b*(x-t))
             for a,b,x in zip(lo,hi,v,strict=True))
    if (upper and dual>0) or ((not upper) and dual<0):
        raise ArithmeticError("fractional dual residual failed")
    if upper:
        assert (t-1)*best[1]<best[0]<=t*best[1]
    else:
        assert t*best[1]<=best[0]<(t+1)*best[1]
    return t

class RatioGrid(QuadraticGrid):
    def block(self,x,weights,cos,sin,selected):
        self.ratio_input=x
        self.ratio_qkv=weights["qkv"]
        self.ratio_score=None
        return super().block(x,weights,cos,sin,selected)

    def softmax(self,a):
        self.ratio_score=a
        return super().softmax(a)

    def mass_box(self):
        if self.ratio_score is None:
            raise ArithmeticError("missing score interval")
        a=self.ratio_score
        shift=a[1].max(dim=-1,keepdim=True).values
        z=add(a,(-shift,-shift))
        e=self.exp_neg(-z[1],-z[0])
        torch=base.torch
        if not bool(((e[0]>=0)&(e[0]<=e[1])&(e[1]<=self.S)).all()):
            raise ArithmeticError("invalid exponential interval")
        return e

    def ratio_values(self,e,values):
        torch=base.torch
        H,Q,K=e[0].shape
        assert values[0].shape[:3]==(H,Q,K)
        O=values[0].shape[-1]
        assert bool((values[0]<=values[1]).all())
        el,eu=(x.tolist() for x in e)
        vl,vu=(x.permute(0,1,3,2).contiguous().tolist() for x in values)
        lower=[];upper=[]
        for h in range(H):
            for q in range(Q):
                for j in range(O):
                    l=ratio_endpoint(el[h][q],eu[h][q],vl[h][q][j],False)
                    u=ratio_endpoint(el[h][q],eu[h][q],vu[h][q][j],True)
                    if l>u:
                        raise ArithmeticError("ratio enclosure inverted")
                    if max(abs(l),abs(u))*H>=base.LIMIT:
                        raise OverflowError("ratio head sum")
                    lower.append(l);upper.append(u)
        lo=torch.tensor(lower,dtype=torch.int64).reshape(H,Q,O)
        hi=torch.tensor(upper,dtype=torch.int64).reshape(H,Q,O)
        return lo.sum(dim=0),hi.sum(dim=0)

    def attention_objectives(self,coeff,p,v,out):
        start=time.monotonic()
        torch=base.torch
        old=super().attention_objectives(coeff,p,v,out)
        H,Q,K=p[0].shape
        D=v[0].shape[-1]
        O=coeff[0].shape[1]
        X=self.ratio_input
        hidden=X[0].shape[-1]
        assert X[0].shape==(K,hidden)
        assert self.ratio_qkv[0].shape==(3*H*D,hidden)
        assert self.ratio_score[0].shape==(H,Q,K)
        # Compose the output row with the head's output projection.
        c=self.matmul(coeff,transform(out,lambda x:x.T.contiguous()))
        c=transform(c,lambda x:x.reshape(Q,O,H,D).permute(2,0,1,3).contiguous())
        prior_values=self.matmul(transform(v,lambda x:x.unsqueeze(1)),
                                 transform(c,lambda x:x.transpose(-1,-2).contiguous()))
        assert prior_values[0].shape==(H,Q,K,O)
        e=self.mass_box()
        ratio=self.ratio_values(e,prior_values)
        # Compose the same signed row with W_v BEFORE enclosing the
        # shared input token coordinates. This preserves cancellation
        # across value coordinates as well as the common attention mass.
        vw=part(self.ratio_qkv,(slice(2*H*D,3*H*D),slice(None)))
        vw=transform(vw,lambda x:x.reshape(H,1,D,hidden).contiguous())
        cv=self.matmul(c,vw)
        fused_values=self.matmul(X,transform(cv,lambda x:x.transpose(-1,-2).contiguous()))
        assert fused_values[0].shape==(H,Q,K,O)
        merged=(torch.maximum(prior_values[0],fused_values[0]),
                torch.minimum(prior_values[1],fused_values[1]))
        if bool((merged[0]>merged[1]).any()):
            raise ArithmeticError("value enclosures disjoint")
        direct=self.ratio_values(e,merged)
        # Independent sound methods may be intersected even if rounding
        # makes one method wider. Every earlier sufficient sign survives.
        ratio_inter=(torch.maximum(old[0],ratio[0]),torch.minimum(old[1],ratio[1]))
        result=(torch.maximum(ratio_inter[0],direct[0]),
                torch.minimum(ratio_inter[1],direct[1]))
        if bool((ratio_inter[0]>ratio_inter[1]).any()) or bool((result[0]>result[1]).any()):
            raise ArithmeticError("attention objective enclosures disjoint")
        old_w=old[1]-old[0]
        ratio_w=ratio_inter[1]-ratio_inter[0]
        new_w=result[1]-result[0]
        self.ratio_stats={
            "objectives":Q*O,
            "fractional_extrema":4*H*Q*O,
            "mass_box_minimum_lower_sum_grid":int(e[0].sum(dim=-1).min()),
            "ordinary_simplex_width":self.width(old),
            "ratio_only_intersection_width":self.width(ratio_inter),
            "fused_value_ratio_intersection_width":self.width(result),
            "ratio_only_objectives_tightened":int((ratio_w<old_w).sum()),
            "additional_fused_objectives_tightened":int((new_w<ratio_w).sum()),
            "total_objectives_tightened":int((new_w<old_w).sum()),
            "prior_projected_value_width":self.width(prior_values),
            "fused_projected_value_width":self.width(merged),
            "projected_values_tightened":int(((merged[1]-merged[0])<(prior_values[1]-prior_values[0])).sum()),
            "projected_value_count":H*Q*K*O,
            "seconds":time.monotonic()-start
        }
        return result


def self_test():
    quadratic_self_test()
    torch=base.torch
    g=RatioGrid(30);S=g.S
    assert ratio_endpoint([0,0],[1,1],[-5,3],False)==-5
    assert ratio_endpoint([0,0],[1,1],[-5,3],True)==3
    assert ratio_endpoint([1,1],[2,2],[-3,1],False)==-2
    assert ratio_endpoint([1,1],[2,2],[-3,1],True)==0
    # Identical value rows share the same uncertain source coordinate.
    # Signed precomposition cancels them exactly.
    g.ratio_input=(torch.tensor([[-S,0],[0,0]],dtype=torch.int64),
                   torch.tensor([[S,0],[2*S,0]],dtype=torch.int64))
    g.ratio_qkv=g.point([[0,0],[0,0],[0,0],[0,0],[S,0],[S,0]])
    g.ratio_score=g.point([[[0,0]]])
    p=g.softmax(g.ratio_score)
    v=g.matmul(g.ratio_input,g.point([[S,S],[0,0]]))
    v=transform(v,lambda x:x.unsqueeze(0))
    out=g.point([[S,0],[0,S]])
    coeff=g.point([[[S,-S]]])
    lo,hi=g.attention_objectives(coeff,p,v,out)
    assert tuple(lo.shape)==(1,1)
    assert int(lo.item())==int(hi.item())==0
    assert g.ratio_stats["additional_fused_objectives_tightened"]==1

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
    for label,grid in [("joint_quadratic",QuadraticGrid(30)),("ratio_fused_value",RatioGrid(30))]:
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
                         "baseline_transported_surrogate_width":transported_width,
                         "transport_stats":getattr(grid,"transport_stats",None),
                         "curvature_stats":getattr(grid,"curvature_stats",None),
                         "quadratic_stats":getattr(grid,"quadratic_stats",None),
                         "ratio_stats":getattr(grid,"ratio_stats",None),
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-15-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, signed headwise projection, fused MLP, Taylor margins and positive-denominator transport and signed local curvature, optional one-objective joint quadratic remainder, common denominator and fused value map; guarded binary64 integer-exact dot backend; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
