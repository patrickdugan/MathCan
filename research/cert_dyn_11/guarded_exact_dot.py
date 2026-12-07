"""Guarded exact-integer dot products using binary64 BLAS.

The fast path assumes conventional IEEE-754 binary64 multiplication and
addition (or fused multiply-add) in the CPU matmul backend. Every input
integer, product and possible partial sum fits the exact integer range.
No approximate float32/TF32 kernels are used. Results are converted back
to int64. This numerical backend contract is not Lean-kernel verified.
"""
import native_interval_block as base

EXACT=(1<<53)-1

class ExactDotMixin:
    def _dot_cap(self,a,b):
        aa=a.abs();bb=b.abs()
        n=a.shape[-1]
        am=base.imax(aa);bm=base.imax(bb)
        if n*am>=base.LIMIT or n*bm>=base.LIMIT:
            raise OverflowError("integer absolute sum")
        cap=min(base.imax(aa.sum(dim=-1))*bm,
                am*base.imax(bb.sum(dim=-2)))
        return am,bm,cap

    def _exact_binary64(self,a,b,cap):
        torch=base.torch
        z=a.to(torch.float64)@b.to(torch.float64)
        if not bool(torch.isfinite(z).all()) or not bool((z==z.trunc()).all()):
            raise ArithmeticError("binary64 exact integer contract violated")
        if float(z.abs().max())>cap:
            raise ArithmeticError("binary64 dot exceeds integer guard")
        self.fast_dots=getattr(self,"fast_dots",0)+1
        return z.to(torch.int64)

    def _checked_dot(self,a,b,mat):
        if not mat:
            return super()._checked_dot(a,b,mat)
        am,bm,cap=self._dot_cap(a,b)
        if cap>=base.LIMIT:
            raise OverflowError("limb accumulator")
        if max(am,bm)<=EXACT and cap<=EXACT:
            return self._exact_binary64(a,b,cap)
        # Absolute-term bound for each chunk. Combining exact integer
        # partial results uses the original global int64 guard.
        n=a.shape[-1]
        per=am*bm
        chunk=n if per==0 else min(n,EXACT//per)
        if max(am,bm)<=EXACT and chunk>=16:
            pieces=[]
            for i in range(0,n,chunk):
                av=a[...,i:i+chunk]
                bv=b[...,i:i+chunk,:]
                _,_,bound=self._dot_cap(av,bv)
                if bound>EXACT:
                    raise ArithmeticError("chunk guard")
                pieces.append(self._exact_binary64(av,bv,bound))
            out=pieces[0]
            for piece in pieces[1:]:
                # All partial signed sums are <= the original absolute
                # dot bound, independently of cancellation and order.
                out=out+piece
            self.fast_chunks=getattr(self,"fast_chunks",0)+len(pieces)
            return out
        self.integer_dots=getattr(self,"integer_dots",0)+1
        return super()._checked_dot(a,b,mat)

    def matmul(self,a,b):
        torch=base.torch
        if a[0].shape[-1]!=b[0].shape[-2]:
            raise ValueError("matmul shape")
        if max(base.magnitude(a),base.magnitude(b))>=base.LIMIT//4:
            raise OverflowError("matmul midpoint")
        ac=base.floor_div(a[0]+a[1],2)
        bc=base.floor_div(b[0]+b[1],2)
        ar=torch.maximum(ac-a[0],a[1]-ac)
        br=torch.maximum(bc-b[0],b[1]-bc)
        au=ac.abs()+ar
        bu=bc.abs()+br
        am,bm,cap=self._dot_cap(au,bu)
        if max(am,bm)<=EXACT and cap<=EXACT:
            c=self._checked_dot(ac,bc,True)
            e=self._sum_checked(self._checked_dot(ac.abs(),br,True),
                self._checked_dot(ar,bc.abs(),True),self._checked_dot(ar,br,True))
            return base.floor_div(c-e,self.S),base.ceil_div(c+e,self.S)
        # The signed split-limb implementation is unchanged. Each limb
        # contraction uses the guarded fast backend or the int64 fallback.
        cl,ch=self._scaled_product(ac,bc,True)
        e=self._sum_checked(self._scaled_product(ac.abs(),br,True)[1],
            self._scaled_product(ar,bc.abs(),True)[1],
            self._scaled_product(ar,br,True)[1])
        return self._sum_checked(cl,-e),self._sum_checked(ch,e)

def self_test(grid):
    """Independent Python integer point products and corner containment."""
    torch=base.torch
    S=grid.S
    a=torch.tensor([[-20*S+7,3*S+9,2*S],[-S,7*S-3,0]],dtype=torch.int64)
    b=torch.tensor([[5*S+7,-S],[-9*S+2,3*S],[S,-4*S+1]],dtype=torch.int64)
    lo,hi=grid.matmul((a,a),(b,b))
    for i,ar in enumerate(a.tolist()):
        for j in range(b.shape[1]):
            exact=sum(x*int(b[k,j]) for k,x in enumerate(ar))
            assert int(lo[i,j])==exact//S and int(hi[i,j])==-(-exact//S)
    # A small direct path dot with signed integers (all intermediates exact).
    aa=torch.tensor([[17,-29,31]],dtype=torch.int64)
    bb=torch.tensor([[2],[-3],[-5]],dtype=torch.int64)
    assert int(grid._checked_dot(aa,bb,True).item())==-34
    assert getattr(grid,"fast_dots",0)>0
