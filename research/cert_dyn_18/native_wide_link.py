"""CERT-DYN-18: wider upstream grid with exact outward regridding.

Keep the identical DYN-17 input box on the 30-bit grid and lift it
exactly to a wider grid. Only upstream arithmetic precision changes;
the unchanged DYN-15 final-block checker receives a directed 30-bit
image. Ideal-real semantics and prior backend assumptions still apply.
"""
import argparse
import hashlib
import json
import math
import resource
import sys
import time
from decimal import Decimal,localcontext
from pathlib import Path

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"cert_dyn_17"))
from native_two_block_link import (base,LinkGrid,assert_box,contains,box_digest,
    source_weights,certify_final,self_test as link_self_test,TARGET_GRID,GRID_BITS)
from native_interval_block import transform,add,neg

# (upstream precision, radius on the common 30-bit input grid).
ARMS=[(30,0),(30,64),(34,0),(34,64),(36,0),(36,32),
      (36,64),(36,128),(36,256),(38,64)]

def regrid(a,source_bits,target_bits):
    assert_box(a)
    if source_bits not in (30,34,36,38) or target_bits not in (30,34,36,38):
        raise ValueError("unsupported grid")
    if source_bits<target_bits:
        factor=1<<(target_bits-source_bits)
        if base.magnitude(a)*factor>=base.LIMIT:
            raise OverflowError("grid lift")
        return transform(a,lambda z:z*factor)
    factor=1<<(source_bits-target_bits)
    return base.floor_div(a[0],factor),base.ceil_div(a[1],factor)

def scaled_ratio(n,d,S,upper):
    """Outward S*n/d on the integer grid, for nonnegative endpoints."""
    if n<0 or d<0:
        raise ValueError("negative ratio endpoint")
    if d==0:
        return S if upper else 0
    v=n*S
    q=-(-v//d) if upper else v//d
    return min(S,max(0,q))

class WideGrid(LinkGrid):
    def __init__(self,bits):
        if bits not in (30,34,36,38):
            raise ValueError("unsupported precision")
        # Prior Grid restricts its original exponential primitives to
        # <=30 bits. This subclass overrides all S*S operations in them.
        self.bits=bits
        self.S=1<<bits
        self.refined=True
        self.split_products=0

    def nonnegative_scaled(self,a,b):
        """Exact floor and ceil of a*b/S for 0<=a,b<=S.
        For B^2=S, split a=ah*B+al,b=bh*B+bl. All intermediate
        tensor integers are bounded by 4*S at these precisions.
        """
        S=self.S;B=1<<(self.bits//2)
        if int(a.min())<0 or int(b.min())<0 or base.imax(a)>S or base.imax(b)>S:
            raise ValueError("nonnegative product domain")
        ah=base.floor_div(a,B);al=a-ah*B
        bh=base.floor_div(b,B);bl=b-bh*B
        cross=ah*bl+al*bh
        rem=(cross%B)*B+al*bl
        q=ah*bh+base.floor_div(cross,B)+base.floor_div(rem,S)
        return q,q+(rem%S!=0).to(base.torch.int64)

    def exp_neg_coarse(self,a,b):
        if self.bits==30:
            return super().exp_neg_coarse(a,b)
        torch=base.torch;S=self.S
        if int(a.min())<0 or bool((a>b).any()):
            raise ValueError("exp interval")
        m=max(0,((base.imax(b)+S-1)//S-1).bit_length())
        zl=base.floor_div(a,1<<m);zu=base.ceil_div(b,1<<m)
        if base.imax(zu)>S:
            raise ArithmeticError("range reduction")
        tl=torch.full_like(zl,S);tu=tl.clone()
        sl=tl.clone();su=tu.clone()
        # Alternating Taylor: degree 17 lower, degree 16 upper.
        for j in range(1,18):
            tl=base.floor_div(self.nonnegative_scaled(tl,zl)[0],j)
            tu=base.ceil_div(self.nonnegative_scaled(tu,zu)[1],j)
            if j%2:
                sl,su=sl-tu,su-tl
            else:
                sl,su=sl+tl,su+tu
            if j==16:
                upper=su.clone()
        lo=sl.clamp(0,S);hi=upper.clamp(0,S)
        for _ in range(m):
            lo=self.nonnegative_scaled(lo,lo)[0]
            hi=self.nonnegative_scaled(hi,hi)[1].clamp(max=S)
        assert_box((lo,hi))
        return lo,hi

    def sigmoid_at(self,x):
        if self.bits==30:
            return super().sigmoid_at(x)
        torch=base.torch;S=self.S
        e,f=self.exp_neg(x.abs(),x.abs())
        lower=[];upper=[]
        for q,l,u in zip(x.reshape(-1).tolist(),e.reshape(-1).tolist(),
                         f.reshape(-1).tolist(),strict=True):
            if q>=0:
                lower.append(scaled_ratio(S,S+u,S,False))
                upper.append(scaled_ratio(S,S+l,S,True))
            else:
                lower.append(scaled_ratio(l,S+l,S,False))
                upper.append(scaled_ratio(u,S+u,S,True))
        result=(torch.tensor(lower,dtype=torch.int64).reshape(x.shape),
                torch.tensor(upper,dtype=torch.int64).reshape(x.shape))
        assert_box(result)
        return result

    def softmax(self,a):
        if self.bits==30:
            return super().softmax(a)
        torch=base.torch;S=self.S
        shift=a[1].max(dim=-1,keepdim=True).values
        z=add(a,(-shift,-shift))
        lo,hi=self.exp_neg(-z[1],-z[0])
        if a[0].shape[-1]*S>=base.LIMIT:
            raise OverflowError("softmax mass sum")
        denhi=lo+hi.sum(dim=-1,keepdim=True)-hi
        denlo=hi+lo.sum(dim=-1,keepdim=True)-lo
        def endpoint(num,den,upper):
            values=[scaled_ratio(n,d,S,upper) for n,d in
                    zip(num.reshape(-1).tolist(),den.reshape(-1).tolist(),strict=True)]
            return torch.tensor(values,dtype=torch.int64).reshape(num.shape)
        p=(endpoint(lo,denhi,False),endpoint(hi,denlo,True))
        assert_box(p)
        if bool((p[0].sum(-1)>S).any()) or bool((p[1].sum(-1)<S).any()):
            raise ArithmeticError("probability simplex excluded")
        return p

def self_test(bits):
    link_self_test()
    torch=base.torch
    for k in (34,36,38):
        g=WideGrid(k);S=g.S
        a=torch.tensor([0,1,S//3,S-1,S],dtype=torch.int64)
        b=torch.tensor([S,S-1,S//7,S-1,S],dtype=torch.int64)
        lo,hi=g.nonnegative_scaled(a,b)
        for x,y,l,u in zip(a.tolist(),b.tolist(),lo.tolist(),hi.tolist(),strict=True):
            assert l==x*y//S and u==-(-x*y//S)
        x=torch.tensor([0,1,S//3,S,3*S,17*S],dtype=torch.int64)
        lo,hi=g.exp_neg(x,x)
        sl,su=g.sigmoid_at(x)
        nl,nu=g.sigmoid_at(-x)
        with localcontext() as ctx:
            ctx.prec=70
            for i,v in enumerate(x.tolist()):
                e=(-Decimal(v)/S).exp()
                sig=1/(1+e);neg_sig=e/(1+e)
                assert Decimal(int(lo[i]))/S<=e<=Decimal(int(hi[i]))/S
                assert Decimal(int(sl[i]))/S<=sig<=Decimal(int(su[i]))/S
                assert Decimal(int(nl[i]))/S<=neg_sig<=Decimal(int(nu[i]))/S
        p=g.softmax(g.point([[[0,0]]]))
        assert bool((p[0]==S//2).all()) and bool((p[1]==S//2).all())
        coarse=g.point([[-5,3]])
        assert contains(regrid(regrid(coarse,30,k),k,30),coarse)
        bad=g.point([[-1,1]])
        out=regrid(bad,k,30)
        assert int(out[0][0,0])==-1 and int(out[1][0,1])==1
    # A wide all-query block on a small source layout.
    if bits!=30:
        g=WideGrid(bits);S=g.S
        zero=lambda a,b:g.point([[0]*b]*a)
        W={"qkv":zero(12,4),"out":zero(4,4),"gate_up":zero(8,4),"down":zero(4,4)}
        X=g.point([[S,0,0,0],[0,S,0,0],[0,0,S,0]])
        c=g.point([[[S]*4]*3]);s=g.point([[[0]*4]*3])
        y,stats=g.forward_all(X,W,c,s,heads=1,chunk=2)
        expected=X[0].double()/S
        for _ in range(2):
            expected=expected/torch.sqrt(expected.square().mean(-1,keepdim=True)+1e-5)
        assert g.contains_float(y,expected)
        assert stats["query_count"]==3

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(len(ARMS)),required=True)
    ap.add_argument("--partial",type=Path)
    args=ap.parse_args()
    import torch
    base.torch=torch
    torch.set_num_threads(1);torch.set_num_interop_threads(1)
    bits,r=ARMS[args.arm]
    self_test(bits)
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody mismatch")
    sys.path.insert(0,str(args.source_root.resolve()))
    from torch.nn.attention import sdpa_kernel,SDPBackend
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM,encode_questions
    model=PureSudokuTRM.from_state_dict(torch.load(args.checkpoint,map_location="cpu",weights_only=True),
                                     dtype=torch.float32).eval()
    model.requires_grad_(False);model.h_cycles=1
    assert len(model.layers)==2 and model.l_cycles==6
    captured={};events=[];hooks=[]
    def pre(idx):
        def hook(_module,inputs):
            captured[(idx,"in")]=inputs[0].detach().clone()
            events.append((idx,"in"))
        return hook
    def post(idx):
        def hook(_module,inputs,output):
            captured[(idx,"out")]=output.detach().clone()
            events.append((idx,"out"))
        return hook
    for i,m in enumerate(model.layers):
        hooks.extend([m.register_forward_pre_hook(pre(i)),m.register_forward_hook(post(i))])
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        try:
            zh,zl=model.init_states(1)
            emb=model.encode_inputs(encode_questions([base.BOARD],"cpu"))
            zh,zl=model.act_step(zh,zl,emb)
        finally:
            for hook in hooks:
                hook.remove()
        assert events==[(i,phase) for _ in range(7) for i in range(2) for phase in ("in","out")]
        assert torch.equal(captured[(0,"out")],captured[(1,"in")])
        assert torch.equal(captured[(1,"out")],zh)
        x0=captured[(0,"in")][0]
        x1=captured[(1,"in")][0]
        selected=[model.puzzle_emb_len+i for i in base.CELLS]
        native_hidden=zh[0,selected]
        native_logits=model.digit_logits(zh)[0,base.CELLS]
        winners=native_logits.argmax(dim=-1).tolist()
    assert tuple(x0.shape)==tuple(x1.shape)==(97,512)
    g=WideGrid(bits);coarse=LinkGrid(GRID_BITS);S=coarse.S
    begin=time.monotonic()
    common_box=coarse.ingress(x0,r)
    box=regrid(common_box,GRID_BITS,bits)
    assert contains(regrid(box,bits,GRID_BITS),common_box) and contains(common_box,regrid(box,bits,GRID_BITS))
    target=coarse.ingress(x1,TARGET_GRID)
    rec={"schema":"cert-dyn-18-native-v1","checkpoint_sha256":base.SHA,"source_commit":base.SOURCE,
         "board":base.BOARD,"arm":args.arm,"grid_bits":GRID_BITS,"upstream_grid_bits":bits,"upstream_radius_grid":r,
         "upstream_radius":r/S,"target_radius_grid":TARGET_GRID,"input_dimension":x0.numel(),
         "input_box_sha256":box_digest(common_box),"wide_input_box_sha256":box_digest(box),"target_box_sha256":box_digest(target),
         "source_two_block_link_exact_fp32":True,"source_h_cycle_capture_count":len(events),
         "scope":"ideal-real two-block final H-update composition from identical common-grid input box, wider upstream arithmetic and directed regrid; no earlier L/H trajectory, deployed FP32 rounding, correctness or independent-board claim",
         "stages":{},"linked_labels":0,"status":"started"}
    def save():
        rec["seconds"]=time.monotonic()-begin
        rec["peak_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if args.partial:
            temp=args.partial.with_suffix(".tmp")
            temp.write_text(json.dumps(rec,indent=2)+"\n")
            temp.replace(args.partial)
    save()
    try:
        W={k:g.ingress(v) for k,v in source_weights(model.layers[0]).items()}
        cos=g.ingress(model.cos.unsqueeze(0));sin=g.ingress(model.sin.unsqueeze(0))
        t=time.monotonic()
        wide_upstream,details=g.forward_all(box,W,cos,sin)
        upstream=regrid(wide_upstream,bits,GRID_BITS)
        assert contains(regrid(upstream,GRID_BITS,bits),wide_upstream)
        # Diagnostic radius needed to contain the entire propagated box.
        # Ingress center endpoints account for exact outward grid rounding.
        center=coarse.ingress(x1,0)
        required=max(0,int((center[0]-upstream[0]).max()),int((upstream[1]-center[1]).max()))
        link=contains(target,upstream)
        rec["stages"]["upstream"]={"status":"completed","seconds":time.monotonic()-t,
            "all_coordinates":upstream[0].numel(),"output_box_sha256":box_digest(upstream),
            "wide_output_box_sha256":box_digest(wide_upstream),
            "wide_output_width":g.width(wide_upstream),"regridded_output_width":coarse.width(upstream),
            "native_center_enclosed":coarse.contains_float(upstream,x1),"wide_native_center_enclosed":g.contains_float(wide_upstream,x1),
            "target_contains_upstream":link,
            "required_target_radius_grid":required,"required_target_radius":required/S,
            "details":details}
        rec["status"]="upstream_completed";save()
    except OverflowError as e:
        rec["stages"]["upstream"]={"status":"overflow_rejected","reason":str(e)}
        rec["status"]="completed";save()
        print(json.dumps(rec,indent=2));return
    # Only use a target certificate after checking exact interval inclusion.
    if link:
        try:
            rec["stages"]["fixed_target"]=certify_final(target,model,selected,winners,native_hidden,native_logits)
            assert rec["stages"]["fixed_target"]["input_box_sha256"]==rec["target_box_sha256"]
            rec["linked_labels"]=rec["stages"]["fixed_target"]["certified_labels"]
        except OverflowError as e:
            rec["stages"]["fixed_target"]={"status":"overflow_rejected","reason":str(e)}
    else:
        rec["stages"]["fixed_target"]={"status":"link_not_admitted"}
    save()
    # The directly propagated box can certify more labels even when a
    # symmetric target cube is insufficient. Preserve target successes.
    try:
        direct=certify_final(upstream,model,selected,winners,native_hidden,native_logits)
        assert direct["input_box_sha256"]==rec["stages"]["upstream"]["output_box_sha256"]
        rec["stages"]["direct"]=direct
        good={r["cell"] for r in direct["rows"] if r["certified"]}
        fixed=rec["stages"]["fixed_target"]
        if fixed["status"]=="completed":
            good.update(r["cell"] for r in fixed["rows"] if r["certified"])
        rec["linked_labels"]=len(good)
    except OverflowError as e:
        rec["stages"]["direct"]={"status":"overflow_rejected","reason":str(e)}
    rec["status"]="completed";save()
    print(json.dumps(rec,indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
