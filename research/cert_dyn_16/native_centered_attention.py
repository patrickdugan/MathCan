"""CERT-DYN-16: centered Q/K/V transport of selected signed objectives.

Keep the DYN-15 ratio/value and one-objective quadratic lower bounds.
Refine at most four still-unresolved signed attention objectives using
an ideal-real centered softmax Taylor expansion. Outward grid arithmetic
uses the existing guarded binary64 integer-exact contraction contract.
"""
import argparse
import json
import math
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09","cert_dyn_10","cert_dyn_11","cert_dyn_12","cert_dyn_13","cert_dyn_14","cert_dyn_15"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform, part, add, neg, cat
from native_coordinate_rms import paired_margins
from native_fused_readout import ReadoutGrid
from native_taylor_readout import TaylorGrid
from native_norm_transport import TransportGrid
from native_ratio_fused_value import RatioGrid, self_test as ratio_self_test

# 0,7*2^-15,15*2^-16,2^-12,9*2^-15,5*2^-14,3*2^-13,2^-11.
RADII_GRID=[0,7<<15,15<<14,1<<18,9<<15,5<<16,3<<17,1<<19]
MAX_OBJECTIVES=4

class CenteredGrid(RatioGrid):
    def block(self,x,weights,cos,sin,selected):
        self.center_cos=cos
        self.center_sin=sin
        self.center_selected=list(selected)
        return super().block(x,weights,cos,sin,selected)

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
        self.centered_parts=(coeff,y0,linear,surrogate)
        return surrogate



    def _sum_heads(self,a):
        H=a[0].shape[0]
        if H*base.magnitude(a)>=base.LIMIT:
            raise OverflowError("centered head sum")
        return transform(a,lambda z:z.sum(dim=0))

    def _sum_all(self,a):
        if a[0].numel()*base.magnitude(a)>=base.LIMIT:
            raise OverflowError("centered scalar sum")
        return transform(a,lambda z:z.sum())

    def _scalar_dot(self,a,b):
        assert a[0].shape==b[0].shape
        t=self.matmul(transform(a,lambda z:z.reshape(1,-1)),
                      transform(b,lambda z:z.reshape(-1,1)))
        return transform(t,lambda z:z.reshape(()))

    def pull_rope(self,a,cos,sin):
        """Adjoint of diag(cos)+diag(sin)*rotate_half.
        Exact for the stored dyadic cos/sin, without orthogonality claims.
        """
        u=self.mul(a,sin)
        D=u[0].shape[-1]
        assert D%2==0
        d=D//2
        # rotate_half^T(z)=(z_second,-z_first).
        adj=cat([part(u,(...,slice(d,None))),neg(part(u,(...,slice(0,d))))])
        return add(self.mul(a,cos),adj)

    def prepare_center(self):
        torch=base.torch
        p,v,_=self.attention_parts
        H,Q,K=p[0].shape
        D=v[0].shape[-1]
        X=self.ratio_input
        hidden=X[0].shape[-1]
        assert X[0].shape==(K,hidden)
        assert self.ratio_qkv[0].shape==(3*H*D,hidden)
        assert len(self.center_selected)==Q
        scale=math.isqrt(D)
        assert scale*scale==D
        xc=base.floor_div(self._sum_checked(X[0],X[1]),2)
        x0=(xc,xc)
        dx=add(X,neg(x0))
        assert bool(((dx[0]<=0)&(dx[1]>=0)).all())
        W=part(self.ratio_qkv,(slice(0,2*H*D),slice(None)))
        Wt=transform(W,lambda z:z.T.contiguous())
        center=self.matmul(x0,Wt)
        delta=self.matmul(dx,Wt)
        def heads(raw,i):
            a=part(raw,(slice(None),slice(i*H*D,(i+1)*H*D)))
            a=transform(a,lambda z:z.reshape(K,H,D).transpose(0,1).contiguous())
            return self.rope(a,self.center_cos,self.center_sin)
        qw,kw,vw=[transform(part(self.ratio_qkv,(slice(i*H*D,(i+1)*H*D),slice(None))),
                           lambda z:z.reshape(H,D,hidden).contiguous()) for i in range(3)]
        self.center_cache=(x0,dx,heads(center,0),heads(center,1),heads(delta,0),heads(delta,1),
                           qw,kw,vw,scale)

    @staticmethod
    def range_grid(a,h):
        # Across the entire row, including every value allowed by every
        # coordinate interval. Python integers for the difference.
        r=int(a[1][h].max())-int(a[0][h].min())
        if r<0:
            raise ArithmeticError("negative range")
        return r

    def centered_objective(self,t,c,y0,out):
        """Bound c dot (x_query + attention - y0).
        c may itself be an interval: for each actual c, hold it fixed
        while expanding the block input along its segment from x0.
        """
        torch=base.torch
        S=self.S
        x0,dx,qall,k0,dqall,dk,qw,kw,vw,scale=self.center_cache
        H,K,D=k0[0].shape
        hidden=x0[0].shape[-1]
        index=self.center_selected[t]
        assert c[0].shape==y0[0].shape==(hidden,)
        assert out[0].shape==(H*D,hidden)
        q0=part(qall,(slice(None),slice(index,index+1),slice(None)))
        dq=part(dqall,(slice(None),slice(index,index+1),slice(None)))
        k0t=transform(k0,lambda z:z.transpose(-1,-2).contiguous())
        dkt=transform(dk,lambda z:z.transpose(-1,-2).contiguous())
        s0=self.divide_int(self.matmul(q0,k0t),scale)
        ds_lin=self.divide_int(add(self.matmul(dq,k0t),self.matmul(q0,dkt)),scale)
        ds_bil=self.divide_int(self.matmul(dq,dkt),scale)
        ds=add(ds_lin,ds_bil)
        # Use the base softmax so this center evaluation does not overwrite
        # the original whole-input score interval saved by RatioGrid.
        p0=base.Grid.softmax(self,s0)
        c2=transform(c,lambda z:z.reshape(1,hidden))
        oc=self.matmul(c2,transform(out,lambda z:z.T.contiguous()))
        oc=transform(oc,lambda z:z.reshape(H,1,D))
        cv=self.matmul(oc,vw)
        cvt=transform(cv,lambda z:z.transpose(-1,-2).contiguous())
        v0=self.matmul(x0,cvt)
        dv=self.matmul(dx,cvt)
        assert v0[0].shape==dv[0].shape==(H,K,1)
        assert bool(((dv[0]<=0)&(dv[1]>=0)).all())
        # F0=E_0[v0], alpha_i=p0_i*(v0_i-F0).
        F0=self.matmul(p0,v0)
        alpha=self.mul(p0,add(transform(v0,lambda z:z.transpose(-1,-2)),neg(F0)))
        at=transform(alpha,lambda z:z.transpose(-1,-2).contiguous())
        # Key contribution at each source token.
        k_rot=self.divide_int(self.mul(at,q0),scale)
        k_input=self.matmul(self.pull_rope(k_rot,self.center_cos,self.center_sin),kw)
        # Query contribution at the selected token, including its key term
        # if the same token is also one of the attention keys.
        q_rot=self.divide_int(self.matmul(alpha,k0),scale)
        qcos=part(self.center_cos,(...,slice(index,index+1),slice(None)))
        qsin=part(self.center_sin,(...,slice(index,index+1),slice(None)))
        q_input=self.matmul(self.pull_rope(q_rot,qcos,qsin),qw)
        v_input=self.mul(transform(p0,lambda z:z.transpose(-1,-2)),cv)
        coeff=self._sum_heads(add(k_input,v_input))
        qr=transform(add(self._sum_heads(q_input),c2),lambda z:z.reshape(hidden))
        updated=add(part(coeff,index),qr)
        coeff=transform(coeff,lambda z:z.clone())
        coeff[0][index]=updated[0]
        coeff[1][index]=updated[1]
        assert coeff[0].shape==dx[0].shape
        lin=self._scalar_dot(coeff,dx)
        center=add(self._sum_all(F0),self._scalar_dot(c,add(part(x0,index),neg(y0))))
        bil=self._sum_all(self.matmul(alpha,transform(ds_bil,lambda z:z.transpose(-1,-2))))
        # Interpolate scores and values from their exact center to actual
        # endpoint (not the Q/K path).  F''=2 Cov(dv,ds)
        # + E[(v-Ev)(ds-Eds)^2].  For ranges a=range(dv),
        # b=range(ds), c=range(v(t)), |R|<=a*b/4+c*b^2/8.
        # v0+dv contains the whole value segment because dv includes 0.
        vr=add(v0,dv)
        remainders=[]
        score_ranges=[]
        value_delta_ranges=[]
        value_ranges=[]
        for h in range(H):
            a=self.range_grid(dv,h)
            b=self.range_grid(ds,h)
            c_range=self.range_grid(vr,h)
            numerator=2*a*b*S+c_range*b*b
            denominator=8*S*S
            remainders.append((numerator+denominator-1)//denominator)
            score_ranges.append(b)
            value_delta_ranges.append(a)
            value_ranges.append(c_range)
        R=sum(remainders)
        if R>=base.LIMIT:
            raise OverflowError("softmax Taylor remainder")
        err=self.point(R)
        bounds=add(add(add(center,lin),bil),(-err[0],err[1]))
        if bool(bounds[0]>bounds[1]):
            raise ArithmeticError("centered attention enclosure inverted")
        return bounds,{
            "center_width":self.width(center),
            "joint_input_linear_width":self.width(lin),
            "score_bilinear_width":self.width(bil),
            "softmax_remainder_grid":R,
            "maximum_score_delta_range_grid":max(score_ranges),
            "maximum_value_delta_range_grid":max(value_delta_ranges),
            "maximum_value_range_grid":max(value_ranges),
            "centered_linear_objective_width":self.width(bounds)
        }

    def transported_margins(self):
        # Compute the complete original DYN-15 candidate, including its
        # one selected quadratic correction. Reconstruct every objective
        # lower sign from the captured surrogate and that actual increment.
        baseline_min,baseline_width=super().transported_margins()
        torch=base.torch
        coeff,y0,old_linear,surrogate=self.centered_parts
        lower=surrogate[0].clone()
        q=self.quadratic_stats
        if q.get("status")=="completed":
            lower[q["token_index"],q["competitor_index"]]=q["new_surrogate_lower_grid"]
        assert [int(row.min()) for row in lower]==baseline_min
        T,O=lower.shape
        # Prioritize one worst objective per unresolved token, then fill
        # the remaining fixed budget with the worst other negative signs.
        negatives=sorted((int(lower[t,j]),t,j) for t in range(T)
                         for j in range(O) if int(lower[t,j])<=0)
        first=[];rest=[];seen=set()
        for item in negatives:
            if item[1] in seen:
                rest.append(item)
            else:
                first.append(item)
                seen.add(item[1])
        targets=(first+rest)[:MAX_OBJECTIVES]
        self.centered_stats={"status":"not_needed","baseline_unresolved_objectives":len(negatives),
            "budget":MAX_OBJECTIVES,"refinements":[],"objectives_recovered":0,
            "objectives_improved":0,"seconds":0.0}
        if not targets:
            return baseline_min,baseline_width
        start=time.monotonic()
        self.centered_stats["status"]="completed"
        try:
            self.prepare_center()
        except OverflowError as e:
            self.centered_stats.update(status="overflow_fallback",reason=str(e),seconds=time.monotonic()-start)
            return baseline_min,baseline_width
        _,_,out=self.attention_parts
        for old,t,j in targets:
            arm_start=time.monotonic()
            row={"token_index":t,"competitor_index":j,"old_scaled_lower_grid":old}
            try:
                b,stats=self.centered_objective(t,part(coeff,(t,j,slice(None))),part(y0,t),out)
                lo=int(old_linear[0][t,j]);hi=int(old_linear[1][t,j])
                candidate_lo=int(b[0]);candidate_hi=int(b[1])
                new_lo=max(lo,candidate_lo)
                new_hi=min(hi,candidate_hi)
                if new_lo>new_hi:
                    raise ArithmeticError("centered and ratio objective bounds disjoint")
                delta=new_lo-lo
                new=old+delta
                if abs(new)>=base.LIMIT:
                    raise OverflowError("centered lower increment")
                lower[t,j]=new
                row.update(stats,status="completed",
                    old_linear_lower_grid=lo,old_linear_upper_grid=hi,
                    centered_lower_grid=candidate_lo,centered_upper_grid=candidate_hi,
                    lower_increment_grid=delta,new_scaled_lower_grid=new,
                    recovered=(old<=0<new))
                self.centered_stats["objectives_improved"]+=int(delta>0)
                self.centered_stats["objectives_recovered"]+=int(old<=0<new)
            except OverflowError as e:
                row.update(status="overflow_fallback",reason=str(e))
            row["seconds"]=time.monotonic()-arm_start
            self.centered_stats["refinements"].append(row)
        self.centered_stats["seconds"]=time.monotonic()-start
        return [int(row.min()) for row in lower],baseline_width


def self_test():
    ratio_self_test()
    torch=base.torch
    # Regression for the inherited refinement dispatch. The previous
    # lexical super() call skipped the centered intermediate capture.
    class DispatchProbe(CenteredGrid):
        def transported_bounds(self):
            a=self.point([[self.S,2*self.S],[3*self.S,4*self.S]])
            self.centered_parts=(None,None,None,a)
            return a
    probe=DispatchProbe(30)
    lb,width=probe.transported_margins()
    assert lb==[probe.S,3*probe.S] and width==0
    assert probe.quadratic_stats["status"]=="not_needed"
    assert probe.centered_stats["status"]=="not_needed"
    g=CenteredGrid(30);S=g.S
    # Adjoint identity with nonorthogonal stored constants; exact grid points.
    q=g.point([[[S,2*S,3*S,-S]]])
    w=g.point([[[2*S,0,-S,S]]])
    cos=g.point([[[S,S//2,S,S//2]]])
    sin=g.point([[[S//2,S,S//2,S]]])
    left=g._scalar_dot(g.rope(q,cos,sin),w)
    right=g._scalar_dot(q,g.pull_rope(w,cos,sin))
    assert int(left[0])==int(left[1])==int(right[0])==int(right[1])
    # One head, 3 keys, 4 hidden coordinates, identity Q/K/V and RoPE.
    # Compare a genuine nonconstant softmax to independent FP64 points.
    I=torch.eye(4,dtype=torch.int64)*S
    X=torch.tensor([[S//2,0,S//4,0],[0,S//4,0,-S//4],
                    [-S//4,0,S//2,0]],dtype=torch.int64)
    rad=S//16
    g.ratio_input=(X-rad,X+rad)
    g.ratio_qkv=(I.repeat(3,1),I.repeat(3,1))
    g.center_cos=g.point([[[S]*4]*3])
    g.center_sin=g.point([[[0]*4]*3])
    g.center_selected=[0]
    g.attention_parts=(g.point([[[S//3]*3]]),g.point([[[0]*4]*3]),(I,I))
    g.prepare_center()
    c=g.point([S,-S,S//2,0])
    y0=g.point([0,0,0,0])
    lo,stats=g.centered_objective(0,c,y0,(I,I))
    for k in range(13):
        dx=torch.tensor([[(k+3*i+5*j)%3-1 for j in range(4)] for i in range(3)],dtype=torch.float64)/16
        x=X.double()/S+dx
        score=x@x[0]/2
        y=x[0]+torch.softmax(score,dim=0)@x
        target=float(y@torch.tensor([1.,-1.,.5,0.],dtype=torch.float64))
        assert int(lo[0])/S<=target<=int(lo[1])/S
    assert stats["softmax_remainder_grid"]>=0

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
    for label,grid in [("ratio_fused_value",RatioGrid(30)),("centered_qkv",CenteredGrid(30))]:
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
                         "centered_stats":getattr(grid,"centered_stats",None),
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-16-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, signed headwise projection, fused MLP, Taylor margins and positive-denominator transport and signed local curvature, optional one-objective joint quadratic remainder, common denominator, fused value map, and up to four centered joint Q/K/V objectives; guarded binary64 integer-exact dot backend; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
