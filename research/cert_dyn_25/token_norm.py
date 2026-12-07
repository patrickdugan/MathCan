"""Tokenwise Euclidean tangent budgets for two ideal-real TRM blocks.

All scalar budgets are nonnegative arbitrary-precision integers on a
2^-48 grid. Dense forward/weight/seed contractions reuse the guarded
directed interval backend. This is a conditional regional certificate.
"""
import math
import time
import sys
from pathlib import Path

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"cert_dyn_24"))
from interval_adjoint import (base,TraceGrid,AdjointGrid,regrid,assert_box,
    transpose,intersection,signed_box_dot_lower)
from native_interval_block import add,neg,part,transform,cat
from native_two_block_link import source_weights

B=48
S=1<<B

def ceildiv(n,d):
    if n<0 or d<=0:
        raise ValueError("nonnegative directed division")
    return (n+d-1)//d

def csqrt(n):
    q=math.isqrt(n)
    return q+int(q*q<n)

def mulup(a,b):
    return ceildiv(a*b,S)

def lift(n,bits):
    if not 0<=bits<=B or n<0:
        raise ValueError("budget scale")
    return n<<(B-bits)

def square_bounds(a):
    """Raw squared Euclidean bounds, in units 2^(-2*grid bits).
    Return lists in row-major order over all leading dimensions.
    """
    assert_box(a)
    d=a[0].shape[-1]
    lo=[];hi=[]
    for l,u in zip(a[0].reshape(-1,d).tolist(),a[1].reshape(-1,d).tolist(),strict=True):
        lo.append(sum(0 if x<=0<=y else min(x*x,y*y) for x,y in zip(l,u,strict=True)))
        hi.append(sum(max(x*x,y*y) for x,y in zip(l,u,strict=True)))
    return lo,hi

def norm_upper(a,bits):
    _,hi=square_bounds(a)
    return [csqrt(x<<(2*(B-bits))) for x in hi]

def max_abs_rows(a,bits):
    assert_box(a)
    torch=base.torch
    return [lift(int(v),bits) for v in torch.maximum(a[0].abs(),a[1].abs()).amax(-1).reshape(-1).tolist()]

def positive_upper(a,bits):
    assert_box(a)
    if int(a[0].min())<0:
        raise ValueError("positive interval")
    return [lift(int(v),bits) for v in a[1].reshape(-1).tolist()]

def weighted_upper(p_hi,values,P):
    """p>=0,sum(p)=1,p_j<=p_hi[j]/P.
    values are nonnegative upper bounds on arbitrary common scale.
    """
    if len(p_hi)!=len(values) or not values or any(x<0 or x>P for x in p_hi) or sum(p_hi)<P or min(values)<0:
        raise ValueError("weighted upper domain")
    return min(max(values),ceildiv(sum(p*v for p,v in zip(p_hi,values,strict=True)),P))

def raw_abs_sum_max(a,dim):
    torch=base.torch
    x=torch.maximum(a[0].abs(),a[1].abs())
    n=x.shape[dim]
    if n*int(x.max())<base.LIMIT:
        return int(x.sum(dim).max())
    y=x if dim==-1 else x.transpose(-1,-2)
    return max(sum(row) for row in y.tolist())

def matrix_cap(grid,W):
    """Upper bound on the spectral norm of every real matrix in W.
    Compute the smaller Gram matrix with directed matmul. Symmetric
    true Gram has spectral radius <= its maximum absolute row sum.
    Keep the independently valid Schur bound as an overflow fallback.
    """
    assert_box(W)
    assert W[0].ndim==2
    bits=grid.bits
    a=raw_abs_sum_max(W,-1);b=raw_abs_sum_max(W,-2)
    schur=csqrt(a*b<<(2*(B-bits)))
    try:
        small=W if W[0].shape[0]<=W[0].shape[1] else transpose(W)
        G=grid.matmul(small,transpose(small))
        r=raw_abs_sum_max(G,-1)
        gram=csqrt(r<<(2*B-bits))
        return min(schur,gram),{"gram_grid":gram,"schur_grid":schur,"status":"completed"}
    except OverflowError as exc:
        return schur,{"schur_grid":schur,"status":"schur_fallback","reason":str(exc)}

def weight_caps(grid,trace,full_mlp):
    w={k:regrid(trace["w_"+k],36,30) for k in ("qkv","out","gate_up","down")}
    H,_,D=trace["k"][0].shape;Hid=H*D
    caps={};audit={}
    def cap(name,W):
        c,a=matrix_cap(grid,W)
        audit[name]={"upper_grid":c,**a}
        return c
    for kind,name in enumerate(("q","k","v")):
        caps[name]=[cap(f"{name}{h}",part(w["qkv"],(slice(None),slice(kind*Hid+h*D,kind*Hid+(h+1)*D)))) for h in range(H)]
    caps["out"]=cap("out",w["out"])
    if full_mlp:
        I=w["down"][0].shape[0]
        caps["gate"]=cap("gate",part(w["gate_up"],(slice(None),slice(0,I))))
        caps["up"]=cap("up",part(w["gate_up"],(slice(None),slice(I,None))))
        caps["down"]=cap("down",w["down"])
    return caps,audit

def rope_caps(cos,sin,bits,paired):
    """Operator norm of the stored RoPE linear map per token.
    Paired equal halves verified on the actual source buffers.
    """
    c=max_abs_rows(cos,bits);s=max_abs_rows(sin,bits)
    if not paired:
        return [x+y for x,y in zip(c,s,strict=True)]
    # The exact 2x2 paired blocks have norm sqrt(c_i²+s_i²).
    # Maxima across coordinates separately still give a valid upper cap.
    return [csqrt(x*x+y*y) for x,y in zip(c,s,strict=True)]

def attention_tangent(trace,e,selected,caps,paired,bits=36):
    """Bound per-query ||d(x+attention)/dt||_2.
    The input tangent radii e apply to every point on the original line.
    """
    H,T,D=trace["k"][0].shape;Q=len(selected);P=1<<bits
    assert len(e)==T and trace["p"][0].shape==(H,Q,T)
    scale=math.isqrt(D);assert scale*scale==D
    q=norm_upper(trace["q"],bits)
    k=norm_upper(trace["k"],bits)
    _,v2=square_bounds(trace["v"])
    m2,_=square_bounds(trace["m"])
    R=rope_caps(trace["cos"],trace["sin"],bits,paired)
    assert len(R)==T
    p_hi=trace["p"][1].tolist()
    head_bounds=[[] for _ in selected]
    max_var=0;max_score=0
    for h in range(H):
        dq=[mulup(mulup(caps["q"][h],R[i]),e[i]) for i in selected]
        dk=[mulup(mulup(caps["k"][h],R[j]),e[j]) for j in range(T)]
        dv=[mulup(caps["v"][h],v) for v in e]
        vv=v2[h*T:(h+1)*T]
        kk=k[h*T:(h+1)*T]
        for i in range(Q):
            p=p_hi[h][i]
            # E||v-Ev||² = E||v||²-||Ev||².
            var=weighted_upper(p,vv,P)-m2[h*Q+i]
            if var<0:
                raise ArithmeticError("negative covariance variance upper")
            sv=csqrt(var<<(2*(B-bits)))
            qn=q[h*Q+i]
            ds=[ceildiv(mulup(dq[i],kk[j])+mulup(qn,dk[j]),scale) for j in range(T)]
            ds2=weighted_upper(p,[x*x for x in ds],P)
            ss=csqrt(ds2)
            # Weighted vector Cauchy-Schwarz for centered covariance.
            head_bounds[i].append(weighted_upper(p,dv,P)+mulup(sv,ss))
            max_var=max(max_var,sv);max_score=max(max_score,ss)
    y=[e[j]+mulup(caps["out"],csqrt(sum(a*a for a in head_bounds[i]))) for i,j in enumerate(selected)]
    h=[mulup(a,b) for a,b in zip(y,positive_upper(trace["t1"],bits),strict=True)]
    return y,h,{"maximum_centered_value_sd_grid":max_var,
        "maximum_score_tangent_rms_grid":max_score,
        "maximum_attention_residual_tangent_grid":max(y),
        "maximum_post_attention_tangent_grid":max(h)}

def first_block_tangent(grid,trace,e,selected,caps,paired):
    _,h,stats=attention_tangent(trace,e,selected,caps,paired)
    a=max_abs_rows(grid.mul(trace["fp"],trace["up"]),36)
    b=max_abs_rows(trace["f"],36)
    t=positive_upper(trace["t2"],36)
    factors=[S+mulup(caps["down"],mulup(caps["gate"],aa)+mulup(caps["up"],bb)) for aa,bb in zip(a,b,strict=True)]
    z=[mulup(mulup(he,f),tt) for he,f,tt in zip(h,factors,t,strict=True)]
    stats.update(maximum_mlp_residual_gain_grid=max(factors),maximum_output_tangent_grid=max(z))
    return z,stats

def intersect_tangent_ball(region,center,e,bits=36):
    """A bound on the token Euclidean displacement also bounds each
    coordinate. Intersect with the independent propagated region.
    """
    torch=base.torch
    scale=1<<(B-bits)
    r=[ceildiv(v,scale) for v in e]
    if max(r)+base.magnitude(center)>=base.LIMIT:
        # The norm bound is too large to be useful as an integer box.
        return region,0
    rad=torch.tensor(r,dtype=torch.int64).unsqueeze(-1)
    box=(center[0]-rad,center[1]+rad)
    out=intersection(region,box)
    return out,int(((out[1]-out[0])<(region[1]-region[0])).sum())

def objective_norms(grid,trace,diff):
    """Interval L2 bounds for the signed MLP pre-RMS readout's
    derivative with respect to the post-attention normalized input.
    All competitors are batched, with a fixed dyadic seed scale.
    """
    t={k:regrid(trace[k],36,30) for k in ("fp","up","f","w_down","w_gate_up")}
    d=regrid(diff,36,30)
    for shift in (12,20):
        factor=1<<shift
        try:
            seed=grid.divide_int(d,factor)
            a=grid.matmul(seed,transpose(t["w_down"]))
            fp_up=grid.mul(t["fp"],t["up"])
            gbar=grid.mul(a,transform(fp_up,lambda z:z.unsqueeze(1)))
            ubar=grid.mul(a,transform(t["f"],lambda z:z.unsqueeze(1)))
            hbar=add(seed,grid.matmul(cat([gbar,ubar]),transpose(t["w_gate_up"])))
            return [factor*x for x in norm_upper(hbar,30)],shift
        except OverflowError:
            if shift==20:
                raise

def certify(model,x0,selected,winners,region,save_stage):
    torch=base.torch
    assert len(selected)==len(winners)==8
    start=time.monotonic()
    wide=TraceGrid(36);adj=AdjointGrid(30)
    allq=list(range(x0.shape[0]))
    Ws=[{k:wide.ingress(v) for k,v in source_weights(layer).items()} for layer in model.layers]
    co=wide.ingress(model.cos.unsqueeze(0));si=wide.ingress(model.sin.unsqueeze(0))
    half=model.cos.shape[-1]//2
    paired=bool(torch.equal(model.cos[...,:half],model.cos[...,half:]) and
                torch.equal(model.sin[...,:half],model.sin[...,half:]))
    X=regrid(region,30,36);center=wide.ingress(x0,0)
    assert bool(((X[0]<=center[0])&(center[1]<=X[1])).all())
    e0=norm_upper(add(region,neg(regrid(center,36,30))),30)
    c1,tc=wide.trace_block(center,Ws[0],co,si,allq,tight=False)
    del tc
    _,tc=wide.trace_block(c1,Ws[1],co,si,selected,tight=False)
    cpre=tc["pre2"];del tc
    z1,t0=wide.trace_block(X,Ws[0],co,si,allq,tight=True)
    caps0,audit0=weight_caps(adj,t0,True)
    e1,gains0=first_block_tangent(wide,t0,e0,allq,caps0,paired)
    tight,n=intersect_tangent_ball(z1,c1,e1)
    info={"budget_bits":B,"paired_rope_verified":paired,"first_block_width":wide.width(z1),
        "first_block_intersection_width":wide.width(tight),"first_block_tightened_coordinates":n,
        "initial_token_tangent_max_grid":max(e0),"first_block":gains0,
        "first_weight_caps":audit0,"elapsed_after_first":time.monotonic()-start}
    save_stage(info,[])
    del t0,z1,c1
    _,t1=wide.trace_block(tight,Ws[1],co,si,selected,tight=True)
    caps1,audit1=weight_caps(adj,t1,False)
    _,h1,gains1=attention_tangent(t1,e1,selected,caps1,paired)
    info.update(second_block=gains1,second_weight_caps=audit1,
                second_pre_rms_width=wide.width(t1["pre2"]))
    save_stage(info,[])
    head=wide.ingress(model.lm_head.weight[2:11])
    rivals=[[j for j in range(9) if j!=w] for w in winners]
    diff=add(transform(part(head,torch.tensor(winners,dtype=torch.long)),lambda z:z.unsqueeze(1)),
             neg(part(head,torch.tensor(rivals,dtype=torch.long))))
    nb,shift=objective_norms(adj,t1,diff)
    assert len(nb)==64
    info["objective_seed_shift"]=shift
    rows=[]
    for i,w in enumerate(winners):
        for j,rival in enumerate(rivals[i]):
            d=part(diff,(i,j))
            c=part(cpre,i);u=part(t1["pre2"],i)
            m0=signed_box_dot_lower(c,d,wide.S)//64
            direct=signed_box_dot_lower(u,d,wide.S)//64
            norm=nb[i*8+j]
            loss=ceildiv(mulup(norm,h1[i]),1<<(B-30))
            bound=m0-loss
            rows.append({"token_index":i,"winner_digit":w+1,"competitor_digit":rival+1,
                "center_lower_grid":m0,"direct_lower_grid":direct,"mlp_row_norm_upper_budget":norm,
                "post_attention_tangent_budget":h1[i],"norm_loss_upper_grid":loss,
                "norm_lower_grid":bound,"norm_certified":bound>0,"direct_certified":direct>0,
                "certified_via_either":max(bound,direct)>0})
        save_stage(info,rows)
    labels=[all(x["certified_via_either"] for x in rows if x["token_index"]==i) for i in range(8)]
    info.update(objectives=rows,label_certified=labels,certified_labels=sum(labels),
        norm_positive=sum(x["norm_certified"] for x in rows),
        direct_positive=sum(x["direct_certified"] for x in rows),
        seconds=time.monotonic()-start)
    return info

def self_test():
    torch=base.torch
    g=AdjointGrid(30)
    # Integer-valued exact dyadic diagonal map; cap equals 3.
    W=g.point([[2*g.S,0],[0,-3*g.S]])
    c,a=matrix_cap(g,W)
    assert c==3*S and a["status"]=="completed"
    assert norm_upper(g.point([[3*g.S,4*g.S]]),30)==[5*S]
    assert weighted_upper([4,8],[1,2],10)==2
    assert mulup(1,1)==1
    # Negative box endpoints and outward Euclidean radius projection.
    lo=g.point([[-g.S,0]])
    assert square_bounds(lo)==([g.S*g.S],[g.S*g.S])
    assert csqrt(17)==5
