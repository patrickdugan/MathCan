"""Directed interval reverse-mode for the two-block ideal-real TRM map.

The derivative is enclosed over the entire forward interval region.
This is distinct from the DYN-23 floating point, point-gradient probe.
The inherited numerical and analytic operator contracts remain explicit.
"""
import math
import time
from pathlib import Path
import sys

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"cert_dyn_18"))
from native_wide_link import base,WideGrid,regrid,assert_box
from native_interval_block import add,neg,part,transform,cat

def transpose(a):
    return transform(a,lambda x:x.transpose(-1,-2).contiguous())

def intersection(a,b):
    torch=base.torch
    z=torch.maximum(a[0],b[0]),torch.minimum(a[1],b[1])
    assert_box(z)
    return z

class TraceGrid(WideGrid):
    def row_dot(self,a,b):
        # Same trailing feature dimension; keep a trailing singleton.
        x=transform(a,lambda v:v.unsqueeze(-2))
        y=transform(b,lambda v:v.unsqueeze(-1))
        return transform(self.matmul(x,y),lambda v:v.squeeze(-2))

    def inv_rms(self,a):
        torch=base.torch;S=self.S;d=a[0].shape[-1]
        left=[];right=[]
        for lo,hi in zip(a[0].reshape(-1,d).tolist(),a[1].reshape(-1,d).tolist(),strict=True):
            mn=sum(0 if l<=0<=u else min(l*l,u*u) for l,u in zip(lo,hi,strict=True))
            mx=sum(max(l*l,u*u) for l,u in zip(lo,hi,strict=True))
            numerator=100000*d*S**4
            den_lo=100000*mn+d*S*S
            den_hi=100000*mx+d*S*S
            l=math.isqrt(numerator//den_hi)
            u=math.isqrt(numerator//den_lo)
            u+=int(u*u*den_lo<numerator)
            if l<=0 or u>=base.LIMIT:
                raise OverflowError("inverse RMS")
            left.append(l);right.append(u)
        shape=(*a[0].shape[:-1],1)
        return tuple(torch.tensor(v,dtype=torch.int64).reshape(shape) for v in (left,right))

    def trace_block(self,x,W,cos,sin,selected,heads=8,tight=True,chunk=8):
        """Forward trace with all key/value tokens retained.
        W uses the original source [out,in] layout.
        Only the requested queries are evaluated; this is exact query
        selection for this transformer block's tokenwise MLP/readout.
        """
        torch=base.torch
        assert_box(x)
        T,Hid=x[0].shape;D=Hid//heads
        scale=math.isqrt(D)
        assert D*heads==Hid and scale*scale==D and D%2==0
        assert len(selected)>0 and len(set(selected))==len(selected)
        assert all(0<=i<T for i in selected)
        w={key:transpose(value) for key,value in W.items()}
        I=w["down"][0].shape[0]
        assert w["qkv"][0].shape==(Hid,3*Hid)
        assert w["gate_up"][0].shape==(Hid,2*I)
        assert w["down"][0].shape==(I,Hid)
        assert w["out"][0].shape==(Hid,Hid)
        raw=self.matmul(x,w["qkv"])
        q,k,v=[transform(part(raw,(slice(None),slice(i*Hid,(i+1)*Hid))),
                    lambda z:z.reshape(T,heads,D).transpose(0,1).contiguous()) for i in range(3)]
        q=self.rope(q,cos,sin);k=self.rope(k,cos,sin)
        q=part(q,(slice(None),selected,slice(None)))
        kt=transpose(k)
        if tight:
            oh=transform(w["out"],lambda z:z.reshape(heads,D,Hid).contiguous())
            pv0=self.matmul(v,oh)
            vw=transform(part(w["qkv"],(slice(None),slice(2*Hid,3*Hid))),
                         lambda z:z.reshape(Hid,heads,D).permute(1,0,2).contiguous())
            pv1=self.matmul(x,self.matmul(vw,oh))
            pv=intersection(pv0,pv1)
        ps=[];ms=[];ats=[]
        for a in range(0,len(selected),chunk):
            b=min(a+chunk,len(selected))
            qs=part(q,(slice(None),slice(a,b),slice(None)))
            p=self.softmax(self.divide_int(self.matmul(qs,kt),scale))
            m=self.simplex_values(p,v) if tight else self.matmul(p,v)
            flat=transform(m,lambda z:z.transpose(0,1).reshape(b-a,Hid).contiguous())
            att=self.matmul(flat,w["out"])
            if tight:
                l=self._extreme(p,pv[0],False)
                u=self._extreme(p,pv[1],True)
                if heads*max(base.imax(l.abs()),base.imax(u.abs()))>=base.LIMIT:
                    raise OverflowError("trace head sum")
                att=intersection(att,(l.sum(0),u.sum(0)))
            ps.append(p);ms.append(m);ats.append(att)
        p=cat(ps,axis=1);m=cat(ms,axis=1);att=cat(ats,axis=0)
        y=add(part(x,selected),att)
        h=self.rms(y)
        gu=self.matmul(h,w["gate_up"])
        g=part(gu,(slice(None),slice(0,I)))
        up=part(gu,(slice(None),slice(I,None)))
        sig=(self.sigmoid_at(g[0])[0],self.sigmoid_at(g[1])[1])
        one=torch.full_like(sig[0],self.S)
        f=self.mul(g,sig)
        fp=add(sig,self.mul(g,self.mul(sig,add((one,one),neg(sig)))))
        zpre=add(h,self.matmul(self.mul(f,up),w["down"]))
        z=self.rms(zpre)
        # Every trace entry is an enclosure of the corresponding ideal-real
        # forward quantity on the same input region.
        trace={"q":q,"k":k,"v":v,"p":p,"m":m,"h":h,"up":up,"f":f,"fp":fp,
               "t1":self.inv_rms(y),"z":z,"t2":self.inv_rms(zpre),"pre2":zpre,
               "cos":cos,"sin":sin,"w_qkv":w["qkv"],"w_out":w["out"],
               "w_gate_up":w["gate_up"],"w_down":w["down"]}
        for a in trace.values():
            assert_box(a)
        return z,trace

def coarse_trace(trace,bits):
    return {k:regrid(v,bits,30) for k,v in trace.items()}

class AdjointGrid(TraceGrid):
    def matmul(self,a,b):
        try:
            return super().matmul(a,b)
        except OverflowError as exc:
            raise OverflowError(
                f"{getattr(self,'phase','unknown')}: {exc}; "
                f"shapes={tuple(a[0].shape)},{tuple(b[0].shape)}; "
                f"max_grid={base.magnitude(a)},{base.magnitude(b)}") from exc

    def rms_pull(self,bar,h,t):
        # D RMS(y)^T bar = t*(bar-h*mean(h*bar)).
        d=h[0].shape[-1]
        mean=self.divide_int(self.row_dot(h,bar),d)
        return self.mul(t,add(bar,neg(self.mul(h,mean))))

    def pull_rope(self,a,cos,sin):
        # Adjoint of the actual stored linear RoPE map, no orthogonality
        # assumption on the finite-precision trigonometric buffers.
        u=self.mul(a,sin)
        d=u[0].shape[-1]//2
        return add(self.mul(a,cos),cat([part(u,(...,slice(d,None))),
                                       neg(part(u,(...,slice(0,d))))]))

    def reverse(self,trace,bar,selected,skip_last_rms=False):
        torch=base.torch
        q,k,v,p,m=[trace[a] for a in ("q","k","v","p","m")]
        H,T,D=k[0].shape;Q=len(selected);Hid=H*D
        assert q[0].shape==(H,Q,D) and bar[0].shape==(Q,Hid)
        assert p[0].shape==(H,Q,T) and m[0].shape==(H,Q,D)
        # The final signed pre-RMS readout skips only the final RMS.
        # Upstream block adjoints include both normalizations.
        self.phase='final_rms'
        zbar=bar if skip_last_rms else self.rms_pull(bar,trace["z"],trace["t2"])
        self.phase='mlp_down'
        abar=self.matmul(zbar,transpose(trace["w_down"]))
        gbar=self.mul(abar,self.mul(trace["fp"],trace["up"]))
        ubar=self.mul(abar,trace["f"])
        self.phase='mlp_gate_up'
        hbar=add(zbar,self.matmul(cat([gbar,ubar]),transpose(trace["w_gate_up"])))
        self.phase='attention_rms'
        ybar=self.rms_pull(hbar,trace["h"],trace["t1"])
        self.phase='attention_output'
        mbar=self.matmul(ybar,transpose(trace["w_out"]))
        mbar=transform(mbar,lambda x:x.reshape(Q,H,D).transpose(0,1).contiguous())
        # Softmax pullback: p*(bar_p - E_p[bar_p]); use the forward
        # weighted-value enclosure for E_p[bar_p]=m dot bar_m.
        self.phase='attention_softmax'
        pbar=self.matmul(mbar,transpose(v))
        mean=self.row_dot(mbar,m)
        sbar=self.mul(p,add(pbar,neg(mean)))
        scale=math.isqrt(D);assert scale*scale==D
        self.phase='attention_qkv'
        qbar=self.divide_int(self.matmul(sbar,k),scale)
        kbar=self.divide_int(self.matmul(transpose(sbar),q),scale)
        vbar=self.matmul(transpose(p),mbar)
        qcos=part(trace["cos"],(slice(None),selected,slice(None)))
        qsin=part(trace["sin"],(slice(None),selected,slice(None)))
        qbar=self.pull_rope(qbar,qcos,qsin)
        kbar=self.pull_rope(kbar,trace["cos"],trace["sin"])
        def flatten(a):
            return transform(a,lambda x:x.transpose(0,1).reshape(-1,Hid).contiguous())
        def scatter(a):
            out=tuple(torch.zeros((T,Hid),dtype=torch.int64) for _ in range(2))
            out[0][selected]=a[0];out[1][selected]=a[1]
            return out
        rawbar=cat([scatter(flatten(qbar)),flatten(kbar),flatten(vbar)])
        # All selected queries contribute at their original token indices.
        self.phase='input_qkv'
        result=add(self.matmul(rawbar,transpose(trace["w_qkv"])),scatter(ybar))
        assert_box(result,(T,Hid))
        return result

def signed_box_dot_lower(gradient,delta,S,restore=1):
    """Exact lower bound on a dot over two independent boxes.
    Sum raw integer products first; divide and round downward once.
    """
    assert_box(gradient);assert_box(delta)
    assert gradient[0].shape==delta[0].shape
    gl,gu,dl,du=(v.reshape(-1).tolist() for v in (*gradient,*delta))
    low=sum(min(a*c,a*d,b*c,b*d) for a,b,c,d in zip(gl,gu,dl,du,strict=True))
    if not isinstance(restore,int) or restore<=0:
        raise ValueError('positive integer scale restoration')
    return (restore*low)//S

def grad_abs_upper(gradient):
    l,u=(v.reshape(-1).tolist() for v in gradient)
    return sum(max(abs(a),abs(b)) for a,b in zip(l,u,strict=True))

def self_test():
    """Small nonzero two-block FP64 diagnostics against autograd.
    Test both full-query upstream and selected-query downstream layout.
    """
    torch=base.torch
    g=TraceGrid(36);a=AdjointGrid(30);S=g.S
    gen=torch.Generator().manual_seed(20261207)
    T,Hid,I=3,4,5
    def weights():
        return {k:g.ingress(torch.randint(-4,5,shape,generator=gen).float()/16)
                for k,shape in (("qkv",(12,4)),("out",(4,4)),("gate_up",(10,4)),("down",(4,5)))}
    W=[weights(),weights()]
    x=torch.tensor([[.5,.25,0.,-.25],[.125,.375,-.5,.25],[-.25,.125,.5,-.375]],dtype=torch.float32)
    cos=g.ingress(torch.tensor([[[1.,.75,1.,.75]]*T],dtype=torch.float32))
    sin=g.ingress(torch.tensor([[[0.,.25,0.,.25]]*T],dtype=torch.float32))
    r=S//128
    X=g.ingress(x,r)
    Z,t0=g.trace_block(X,W[0],cos,sin,list(range(T)),heads=1,tight=True,chunk=2)
    _,t1=g.trace_block(Z,W[1],cos,sin,[1],heads=1,tight=True)
    c=torch.tensor([[1.,-.5,.25,-.75]],dtype=torch.float64)
    bar=a.ingress(c.float())
    A=a.reverse(coarse_trace(t1,36),bar,[1],True)
    grad=a.reverse(coarse_trace(t0,36),A,list(range(T)))
    # Independent direct FP64 reference; the two final RMS factors use
    # the same exact decoded weights and stored RoPE constants.
    def fp64_block(inp,W,skip):
        w={k:v[0].double().T/S for k,v in W.items()}
        q,k,v=(inp@w["qkv"]).chunk(3,-1)
        def rope(v):
            l,r=v.chunk(2,-1)
            return v*cos[0][0].double()/S+torch.cat((-r,l),-1)*sin[0][0].double()/S
        def rms(v):
            return v/torch.sqrt(v.square().mean(-1,keepdim=True)+1/100000)
        h=rms(inp+(torch.softmax(rope(q)@rope(k).T/2,dim=-1)@v)@w["out"])
        g,u=(h@w["gate_up"]).chunk(2,-1)
        z=h+(g*torch.sigmoid(g)*u)@w["down"]
        return z if skip else rms(z)
    for step in (-1,0,1):
        p=(x.double()+step/256).requires_grad_(True)
        out=fp64_block(fp64_block(p,W[0],False),W[1],True)
        score=(out[1]*c[0]).sum()
        ref,=torch.autograd.grad(score,p)
        assert a.contains_float(grad,ref)
    # Scale the *actual* readout seed by a positive dyadic factor,
    # enclose both reverse passes and restore the exact integer factor.
    shift=8
    scaled=a.divide_int(bar,1<<shift)
    As=a.reverse(coarse_trace(t1,36),scaled,[1],True)
    gs=a.reverse(coarse_trace(t0,36),As,list(range(T)))
    for step in (-1,0,1):
        p=(x.double()+step/256).requires_grad_(True)
        out=fp64_block(fp64_block(p,W[0],False),W[1],True)
        score=(out[1]*c[0]).sum()
        ref,=torch.autograd.grad(score,p)
        assert a.contains_float(gs,ref/(1<<shift))
    # Exact directed dot floor, including restoration before rounding.
    assert signed_box_dot_lower(a.point([-3,2]),a.point([1,-1]),a.S)==-1
    for scale in (1,8,4096,1<<20):
        assert signed_box_dot_lower(a.point([-3,2]),a.point([1,-1]),a.S,scale)==(-5*scale)//a.S

def certify(model,x0,selected,winner,region,save_objective):
    """One fixed token; all eight competitors. Reuse regional traces.
    Certify the pre-final-RMS margin using a mean-value interval dot.
    """
    torch=base.torch
    wide=TraceGrid(36);adj=AdjointGrid(30);S=adj.S
    from native_two_block_link import source_weights
    Ws=[{k:wide.ingress(v) for k,v in source_weights(b).items()} for b in model.layers]
    cos=wide.ingress(model.cos.unsqueeze(0));sin=wide.ingress(model.sin.unsqueeze(0))
    head=wide.ingress(model.lm_head.weight[2:11])
    assert len(selected)==1 and len(model.layers)==2
    T=x0.shape[0];allq=list(range(T))
    # The exact FP32 center is contained in this directed point enclosure.
    center=wide.ingress(x0,0)
    X=regrid(region,30,36)
    assert bool(((X[0]<=center[0])&(center[1]<=X[1])).all())
    start=time.monotonic()
    # A simple directed point trace avoids a second full simplex pass.
    c1,_=wide.trace_block(center,Ws[0],cos,sin,allq,tight=False)
    _,ct=wide.trace_block(c1,Ws[1],cos,sin,selected,tight=False)
    center_pre=ct["pre2"]
    del ct,c1
    # Region trace is dependency-aware; retain all queries in the first
    # block and the target query plus all keys in the second block.
    t=time.monotonic()
    z1,t0=wide.trace_block(X,Ws[0],cos,sin,allq,tight=True)
    _,t1=wide.trace_block(z1,Ws[1],cos,sin,selected,tight=True)
    regional_pre=t1["pre2"]
    trace_seconds=time.monotonic()-t
    info={"center_and_trace_seconds":time.monotonic()-start,
          "regional_trace_seconds":trace_seconds,
          "first_block_width":wide.width(z1),
          "second_pre_rms_width":wide.width(regional_pre)}
    t0=coarse_trace(t0,36);t1=coarse_trace(t1,36)
    delta=add(region,neg(regrid(center,36,30)))
    rows=[]
    save_objective(info,rows)
    # Fixed roster; no objective or sample-based selection after running.
    for rival in range(9):
        if rival==winner:
            continue
        ts=time.monotonic()
        diff=add(part(head,slice(winner,winner+1)),neg(part(head,slice(rival,rival+1))))
        # Scalar signed dots use arbitrary-precision integer endpoints.
        # Avoid a dense contraction guard for a single scalar result.
        m0l=signed_box_dot_lower(center_pre,diff,wide.S)//(1<<6)
        dl=signed_box_dot_lower(regional_pre,diff,wide.S)//(1<<6)
        row={"winner_digit":winner+1,"competitor_digit":rival+1,
             "center_lower_grid":m0l,"regional_direct_lower_grid":dl,
             "direct_certified":dl>0,"adjoint_certified":False,
             "certified_via_either":dl>0,"attempts":[]}
        # The reverse map is linear in the objective seed at any fixed
        # forward point. A positive dyadic scaling therefore commutes
        # with both exact pullbacks. Enclose the scaled derivative and
        # multiply its integer dot numerator by the exact factor before
        # the final downward division. No relaxation of the dot guards.
        for shift in (12,20):
            factor=1<<shift
            attempt_start=time.monotonic()
            phase="second_block"
            try:
                bar=adj.divide_int(regrid(diff,36,30),factor)
                upstream=adj.reverse(t1,bar,selected,skip_last_rms=True)
                phase="first_block"
                gradient=adj.reverse(t0,upstream,allq)
                phase="mean_value_dot"
                loss=signed_box_dot_lower(gradient,delta,S,restore=factor)
                lower=m0l+loss
                row["attempts"].append({"shift":shift,"status":"completed",
                                        "seconds":time.monotonic()-attempt_start})
                row.update(status="completed",seed_shift=shift,
                    gradient_abs_l1_upper_grid=factor*grad_abs_upper(gradient),
                    gradient_scaled_interval_width=adj.width(gradient),
                    gradient_interval_width=adj.width(gradient)*factor,
                    integrated_delta_lower_grid=loss,adjoint_lower_grid=lower,
                    adjoint_certified=lower>0,certified_via_either=max(lower,dl)>0)
                break
            except OverflowError as exc:
                row["attempts"].append({"shift":shift,"status":"overflow_rejected",
                    "phase":phase,"reason":str(exc),"seconds":time.monotonic()-attempt_start})
        else:
            row.update(status="overflow_rejected")
        row["seconds"]=time.monotonic()-ts
        rows.append(row)
        save_objective(info,rows)
    info.update(objectives=rows,
                adjoint_completed_count=sum(r["status"]=="completed" for r in rows),
                adjoint_overflow_count=sum(r["status"]=="overflow_rejected" for r in rows),
                adjoint_certified_count=sum(r["adjoint_certified"] for r in rows),
                direct_certified_count=sum(r["direct_certified"] for r in rows),
                union_certified_count=sum(r["certified_via_either"] for r in rows),
                label_certified=all(r["certified_via_either"] for r in rows),
                label_adjoint_certified=all(r["adjoint_certified"] for r in rows),
                seconds=time.monotonic()-start)
    return info
