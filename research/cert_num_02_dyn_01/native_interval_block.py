"""Outward-rounded integer intervals for one native TRM block and digit readout.

Semantics: ideal real arithmetic, exact FP32-decoded weights and stored RoPE
buffers, mathematical softmax/SiLU/RMSNorm (epsilon=1/100000). Inputs are a
coordinate box around a captured FP32 final H-block input; outputs concern
eight predetermined tokens. No floating point arithmetic is trusted for
the interval operations after exact FP32-to-grid ingress. The analytic
interval rules and Torch int64 operations are not yet Lean-kernel checked.
"""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
import hashlib
import json
import math
from pathlib import Path
import resource
import sys
import time

SHA="932b5e0df4e90021c21a064d4e716154086c46fda7afa676ea294484a30e38c3"
SOURCE="d93fb15ec5d9e87caefb5a7c8c983d982ef08e6c"
BOARD="53..7....6..195....98....6.8...6...34..8.3..17...2...6.6....28....419..5....8..79"
LIMIT=2**62
CELLS=list(range(8))

def floor_div(x,d):
    return torch.div(x,d,rounding_mode="floor")

def ceil_div(x,d):
    return -floor_div(-x,d)

def ceil_sqrt(n):
    q=math.isqrt(n)
    return q+(q*q<n)

def imax(x):
    return int(x.max())

def magnitude(i):
    return max(imax(i[0].abs()),imax(i[1].abs()))

def add(a,b):
    if magnitude(a)+magnitude(b)>=LIMIT:
        raise OverflowError("interval addition")
    return a[0]+b[0],a[1]+b[1]

def neg(a):
    return -a[1],-a[0]

def part(a,index):
    return a[0][index],a[1][index]

def transform(a,f):
    return f(a[0]),f(a[1])

def cat(a,axis=-1):
    return tuple(torch.cat([x[j] for x in a],dim=axis) for j in (0,1))

class Grid:
    def __init__(self,bits,refined=True):
        if not 16<=bits<=30 or bits%2:
            raise ValueError("grid bits")
        self.bits=bits
        self.S=1<<bits
        self.refined=refined
        self.split_products=0

    def ingress(self,x,r=0):
        if x.dtype!=torch.float32 or not bool(torch.isfinite(x).all()):
            raise ValueError("expected finite FP32 data")
        if r<0:
            raise ValueError("negative radius")
        # Binary32 -> binary64 is exact; multiplication by a power of two
        # is exact for these finite bounded inputs. Floor/ceil give integer
        # outward endpoints before any interval operation.
        z=x.detach().cpu().double()*self.S
        if float(z.abs().max())+r>=2**50:
            raise OverflowError("ingress bound")
        return z.floor().to(torch.int64)-r,z.ceil().to(torch.int64)+r

    def point(self,x):
        v=torch.tensor(x,dtype=torch.int64)
        return v,v

    def _checked_dot(self,a,b,mat):
        aa=a.abs();bb=b.abs()
        if mat:
            n=a.shape[-1]
            if n*imax(aa)>=LIMIT or n*imax(bb)>=LIMIT:
                raise OverflowError("limb sum guard")
            cap=min(imax(aa.sum(dim=-1))*imax(bb),
                    imax(aa)*imax(bb.sum(dim=-2)))
        else:
            cap=imax(aa)*imax(bb)
        if cap>=LIMIT:
            raise OverflowError("limb accumulator")
        return a@b if mat else a*b

    def _sum_checked(self,*xs):
        if sum(imax(x.abs()) for x in xs)>=LIMIT:
            raise OverflowError("limb recombination")
        result=xs[0]
        for x in xs[1:]:
            result=result+x
        return result

    def _scaled_product(self,a,b,mat):
        """Floor/ceil exact signed product (or dot) divided by S.
        Split each integer at B, where B^2=S. All limb operations
        have explicit integer bounds; no float conversion."""
        self.split_products+=1
        B=1<<(self.bits//2)
        S=self.S
        ah=floor_div(a,B);al=a-ah*B
        bh=floor_div(b,B);bl=b-bh*B
        ph=self._checked_dot(ah,bh,mat)
        cross=self._sum_checked(self._checked_dot(ah,bl,mat),
                                self._checked_dot(al,bh,mat))
        pl=self._checked_dot(al,bl,mat)
        cq=floor_div(cross,B);cr=cross-cq*B
        lq=floor_div(pl,S);lr=pl-lq*S
        remainder=cr*B+lr # <2*S, exact
        out=self._sum_checked(ph,cq,lq,floor_div(remainder,S))
        return out,self._sum_checked(out,(remainder%S!=0).to(torch.int64))

    def mul(self,a,b):
        if magnitude(a)*magnitude(b)<LIMIT:
            p=[x*y for x in a for y in b]
            lo=torch.minimum(torch.minimum(p[0],p[1]),torch.minimum(p[2],p[3]))
            hi=torch.maximum(torch.maximum(p[0],p[1]),torch.maximum(p[2],p[3]))
            return floor_div(lo,self.S),ceil_div(hi,self.S)
        if not self.refined:
            raise OverflowError("elementwise product")
        products=[self._scaled_product(x,y,False) for x in a for y in b]
        lo=products[0][0];hi=products[0][1]
        for x,y in products[1:]:
            lo=torch.minimum(lo,x);hi=torch.maximum(hi,y)
        return lo,hi

    def matmul(self,a,b):
        if a[0].shape[-1]!=b[0].shape[-2]:
            raise ValueError("matmul shape")
        if max(magnitude(a),magnitude(b))>=LIMIT//4:
            raise OverflowError("matmul midpoint")
        ac=floor_div(a[0]+a[1],2)
        bc=floor_div(b[0]+b[1],2)
        ar=torch.maximum(ac-a[0],a[1]-ac)
        br=torch.maximum(bc-b[0],b[1]-bc)
        au=ac.abs()+ar
        bu=bc.abs()+br
        n=a[0].shape[-1]
        if n*imax(au)>=LIMIT or n*imax(bu)>=LIMIT:
            raise OverflowError("matmul norm sums")
        cap=min(imax(au.sum(dim=-1))*imax(bu),
                imax(au)*imax(bu.sum(dim=-2)))
        if cap<LIMIT:
            c=ac@bc
            e=ac.abs()@br+ar@bc.abs()+ar@br
            return floor_div(c-e,self.S),ceil_div(c+e,self.S)
        if not self.refined:
            raise OverflowError("matmul accumulator")
        cl,ch=self._scaled_product(ac,bc,True)
        e=self._sum_checked(self._scaled_product(ac.abs(),br,True)[1],
                            self._scaled_product(ar,bc.abs(),True)[1],
                            self._scaled_product(ar,br,True)[1])
        return self._sum_checked(cl,-e),self._sum_checked(ch,e)

    def divide_int(self,a,n):
        if n<=0:
            raise ValueError("nonpositive divisor")
        return floor_div(a[0],n),ceil_div(a[1],n)

    def exp_neg_coarse(self,a,b):
        """Enclose exp(-x) for 0<=a/S<=x<=b/S using alternating Taylor."""
        S=self.S
        if int(a.min())<0 or bool((a>b).any()):
            raise ValueError("exp interval")
        m=max(0,((imax(b)+S-1)//S-1).bit_length())
        zl=floor_div(a,1<<m)
        zu=ceil_div(b,1<<m)
        if imax(zu)>S:
            raise ValueError("range reduction")
        tl=torch.full_like(zl,S)
        tu=tl.clone()
        sl=tl.clone()
        su=tu.clone()
        upper=None
        for j in range(1,14):
            tl=floor_div(tl*zl,S*j)
            tu=ceil_div(tu*zu,S*j)
            if j%2:
                sl,su=sl-tu,su-tl
            else:
                sl,su=sl+tl,su+tu
            if j==12:
                upper=su.clone()
        # The degree-13 sum is a lower bound, degree-12 an upper
        # bound on [0,1], by the alternating-series remainder.
        lo=sl.clamp(0,S)
        hi=upper.clamp(0,S)
        for _ in range(m):
            lo=floor_div(lo*lo,S)
            hi=ceil_div(hi*hi,S).clamp(max=S)
        if bool((lo>hi).any()):
            raise ArithmeticError("exp enclosure inverted")
        return lo,hi

    def exp_neg(self,a,b):
        if not self.refined or torch.equal(a,b):
            return self.exp_neg_coarse(a,b)
        # Evaluate the monotone endpoints separately; using a single
        # interval polynomial loses cancellation between alternating terms.
        return self.exp_neg_coarse(b,b)[0],self.exp_neg_coarse(a,a)[1]

    def sigmoid_at(self,x):
        S=self.S
        e,f=self.exp_neg(x.abs(),x.abs())
        lo=torch.where(x>=0,floor_div(S*S,S+f),floor_div(S*e,S+e))
        hi=torch.where(x>=0,ceil_div(S*S,S+e),ceil_div(S*f,S+f))
        return lo,hi

    def silu(self,a):
        # Sigmoid monotonicity; interval multiplication also handles the
        # nonmonotonicity of SiLU on negative inputs.
        slo=self.sigmoid_at(a[0])[0]
        shi=self.sigmoid_at(a[1])[1]
        return self.mul(a,(slo,shi))

    def softmax(self,a):
        S=self.S
        shift=a[1].max(dim=-1,keepdim=True).values
        z=add(a,(-shift,-shift))
        lo,hi=self.exp_neg(-z[1],-z[0])
        # Monotonicity of e_i/(e_i+sum_{j!=i} e_j).
        denhi=lo+hi.sum(dim=-1,keepdim=True)-hi
        denlo=hi+lo.sum(dim=-1,keepdim=True)-lo
        lower=torch.where(denhi>0,floor_div(lo*S,denhi.clamp(min=1)),0)
        upper=torch.where(denlo>0,ceil_div(hi*S,denlo.clamp(min=1)),S)
        return lower.clamp(0,S),upper.clamp(0,S)

    def rms(self,a):
        S=self.S
        d=a[0].shape[-1]
        aa=a[0].abs()
        bb=a[1].abs()
        lo=torch.where((a[0]<=0)&(a[1]>=0),0,torch.minimum(aa,bb))
        hi=torch.maximum(aa,bb)
        lo2=[sum(v*v for v in row) for row in lo.reshape(-1,d).tolist()]
        hi2=[sum(v*v for v in row) for row in hi.reshape(-1,d).tolist()]
        numerator=d*S**4*100000
        left=[];right=[]
        for u,v in zip(lo2,hi2,strict=True):
            denhi=100000*v+d*S*S
            denlo=100000*u+d*S*S
            left.append(math.isqrt(numerator//denhi))
            right.append(ceil_sqrt((numerator+denlo-1)//denlo))
        shape=(*a[0].shape[:-1],1)
        fac=(torch.tensor(left,dtype=torch.int64).reshape(shape),
             torch.tensor(right,dtype=torch.int64).reshape(shape))
        return self.mul(a,fac)

    def rope(self,a,cos,sin):
        d=a[0].shape[-1]
        h=d//2
        rot=cat([neg(part(a,(...,slice(h,None)))),part(a,(...,slice(0,h)))])
        return add(self.mul(a,cos),self.mul(rot,sin))

    def width(self,a):
        return int((a[1]-a[0]).max())/self.S

    def contains_float(self,a,x):
        # Used as a diagnostic against native execution, never as proof
        # of a floating-point backend.
        z=x.detach().cpu().double()*self.S
        return bool(((a[0].double()<=z)&(z<=a[1].double())).all())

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
        value=self.matmul(prob,v)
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
    g=Grid(24); S=g.S
    lo,hi=g.exp_neg(torch.tensor([0,S//4,S,2*S,10*S,20*S]),torch.tensor([0,S//4,S,2*S,10*S,20*S]))
    with localcontext() as c:
        c.prec=65
        for x,l,u in zip([0,S//4,S,2*S,10*S,20*S],lo.tolist(),hi.tolist(),strict=True):
            v=(-Decimal(x)/S).exp()
            assert Decimal(l)/S<=v<=Decimal(u)/S
    a=(torch.tensor([[-S,0]]),torch.tensor([[S,2*S]]))
    b=(torch.tensor([[S],[-S]]),torch.tensor([[2*S],[S]]))
    z=g.matmul(a,b)
    for x in (-S,0,S):
        for y in (0,S,2*S):
            for u in (S,2*S):
                for v in (-S,S):
                    value=(x*u+y*v)//S
                    assert int(z[0][0,0])<=value<=int(z[1][0,0])
    p=g.softmax(g.point([[0,0]]))
    assert int(p[0][0,0])<=S//2<=int(p[1][0,0])
    a=g.point([[3*S,4*S]])
    n=g.rms(a)
    expected=torch.tensor([[3.,4.]],dtype=torch.float64)/math.sqrt(12.5+1e-5)
    assert g.contains_float(n,expected)
    g=Grid(30);S=g.S
    a=g.point([[-20*S+1,3*S+3]])
    b=g.point([[5*S+7],[-9*S+2]])
    lo,hi=g.matmul(a,b)
    exact=(-20*S+1)*(5*S+7)+(3*S+3)*(-9*S+2)
    assert int(lo[0,0])==exact//S and int(hi[0,0])==-(-exact//S)
    assert g.split_products>0
    # Signed elementwise split path as well.
    lo,hi=g.mul(g.point([-20*S+1]),g.point([5*S+7]))
    exact=(-20*S+1)*(5*S+7)
    assert int(lo[0])==exact//S and int(hi[0])==-(-exact//S)
    print("interval primitive and split-limb self-tests passed",file=sys.stderr)

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    return h.hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path,nargs="?")
    ap.add_argument("source_root",type=Path,nargs="?")
    ap.add_argument("--arm",type=int,choices=range(9),default=None)
    args=ap.parse_args()
    global torch
    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    self_test()
    if args.checkpoint is None:
        return
    if args.source_root is None or digest(args.checkpoint)!=SHA:
        raise ValueError("checkpoint/source")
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
    h1=block.register_forward_pre_hook(pre)
    h2=block.register_forward_hook(post)
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        try:
            zh,zl=model.init_states(1)
            emb=model.encode_inputs(encode_questions([BOARD],"cpu"))
            zh,zl=model.act_step(zh,zl,emb)
        finally:
            h1.remove();h2.remove()
        if not torch.equal(zh,captured["output"]):
            raise ValueError("last H-block capture parity")
        selected=[model.puzzle_emb_len+i for i in CELLS]
        x=captured["input"][0]
        native_h=zh[0,selected]
        native_logits=model.digit_logits(zh)[0,CELLS]
        winners=native_logits.argmax(dim=-1).tolist()
    source_weights={"qkv":block.qkv_proj.weight,"out":block.o_proj.weight,
        "gate_up":block.gate_up_proj.weight,"down":block.down_proj.weight,
        "head":model.lm_head.weight[2:11]}
    assert tuple(x.shape)==(97,512)
    assert tuple(source_weights["gate_up"].shape)==(3072,512)
    arms=[(24,None,False),(24,None,True),(26,None,True),(28,None,True),
          (30,None,True),(30,24,True),(30,20,True),(30,16,True),(30,12,True)]
    if args.arm is not None:
        arms=[arms[args.arm]]
    records=[]
    start=time.monotonic()
    for bits,power,refined in arms:
        g=Grid(bits,refined); S=g.S
        r=0 if power is None else 1<<(bits-power)
        t=time.monotonic()
        try:
            weights={k:g.ingress(w) for k,w in source_weights.items()}
            # These exact stored RoPE buffers are mathematical constants for
            # this certificate, not certified approximations to real sin/cos.
            co=g.ingress(model.cos.unsqueeze(0))
            si=g.ingress(model.sin.unsqueeze(0))
            z,logits,widths=g.block(g.ingress(x,r),weights,co,si,selected)
            assert all(bool((i[0]<=i[1]).all()) for i in (z,logits))
            rows=[]
            for i,winning in enumerate(winners):
                margin=int(logits[0][i,winning])-max(int(logits[1][i,j]) for j in range(9) if j!=winning)
                rows.append({"cell":CELLS[i],"native_digit":winning+1,
                    "lower":logits[0][i].tolist(),"upper":logits[1][i].tolist(),
                    "certified_margin_grid":margin,"preserved":margin>0})
            records.append({"bits":bits,"radius_grid":r,"radius":r/S,"status":"completed","refined":refined,"split_products":g.split_products,
                "certified_digits":sum(row["preserved"] for row in rows),
                "native_hidden_enclosed":g.contains_float(z,native_h),
                "native_logits_enclosed":g.contains_float(logits,native_logits),
                "maximum_stage_interval_widths":widths,"rows":rows,
                "seconds":time.monotonic()-t})
        except OverflowError as e:
            records.append({"bits":bits,"radius_grid":r,"radius":r/S,
                "status":"overflow_rejected","refined":refined,"split_products":g.split_products,"reason":str(e),"seconds":time.monotonic()-t})
    print(json.dumps({"checkpoint_sha256":SHA,"source_commit":SOURCE,"board":BOARD,
        "input_dimension":x.numel(),"cells":CELLS,"source_last_block_parity":True,
        "arms":records,"seconds":time.monotonic()-start,
        "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "scope":"ideal-real last H-update transformer block plus digit head, whole coordinate box at its captured input, eight selected output tokens; fixed exact stored RoPE; no upstream tube, deployment-roundoff, task correctness, or Lean proof"},indent=2))
if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
