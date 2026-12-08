"""Exact dyadic H-state injection bridge.

Each finite binary32 value is decoded as an integer in units of 2^-149.
The primary certificate domain is the exact real sum of two independent
operand boxes, rounded outward once to the existing 30-bit grid.
Rounded-addition image bounds are separate conditional IEEE RN-even
diagnostics; they are admitted only by exact region containment.
"""
import hashlib
import json
import random

UNIT=1<<119
OPERAND_RADIUS=8
RADII=(0,1,2,4,8,16)

def decode(bits):
    if type(bits) is not int or not 0<=bits<=0xffffffff:
        raise ValueError("bits")
    e=(bits>>23)&255
    f=bits&0x7fffff
    if e==255:
        raise ValueError("nonfinite binary32")
    n=f if e==0 else ((1<<23)+f)<<(e-1)
    return -n if bits>>31 else n

MAX_FINITE=decode(0x7f7fffff)

def rn(n):
    """Exact nearest-even rounding of a dyadic integer in 2^-149 units.
    Reject results beyond the finite binary32 range.
    """
    a=abs(n)
    step=1<<max(0,a.bit_length()-24)
    q,r=divmod(a,step)
    q+=int(2*r>step or (2*r==step and q&1))
    y=q*step
    if y>MAX_FINITE:
        raise OverflowError("rounded injection overflow")
    return -y if n<0 else y

def oracle(n):
    """Independent ordered-positive-bit nearest-neighbor search."""
    a=abs(n)
    if a>MAX_FINITE:
        raise ValueError("oracle domain")
    lo,hi=0,0x7f7fffff
    while lo<hi:
        mid=(lo+hi+1)//2
        if decode(mid)<=a:
            lo=mid
        else:
            hi=mid-1
    x=decode(lo)
    if x!=a:
        y=decode(lo+1)
        if y-a<a-x or (y-a==a-x and lo&1):
            x=y
    return -x if n<0 else x

def bounds(n,radius,rounded):
    if type(radius) is not int or radius<0:
        raise ValueError("radius")
    l=n-2*radius*UNIT
    u=n+2*radius*UNIT
    if rounded:
        l,u=rn(l),rn(u)
    return l//UNIT,-(-u//UNIT)

def sha_array(x):
    a=x.detach().cpu().contiguous().numpy().astype("<f4",copy=False)
    return hashlib.sha256(a.tobytes()).hexdigest()

def bridge(h,l,x):
    """Return the primary 30-bit image and exact per-radius link diagnostics.
    h and l are the actual operands of the final native H update.
    x is its captured first-block native input. The exact RN check
    binds the source addition at the captured operands.
    """
    import torch
    shape=(97,512)
    for v in (h,l,x):
        if tuple(v.shape)!=shape or v.dtype!=torch.float32 or not bool(torch.isfinite(v).all()):
            raise ValueError("operand shape/dtype/domain")
    def values(v):
        a=v.detach().cpu().contiguous().numpy().astype("<f4",copy=False)
        return [decode(int(b)) for b in a.view("<u4").reshape(-1)]
    hv,lv,xv=map(values,(h,l,x))
    sums=[a+b for a,b in zip(hv,lv,strict=True)]
    if any(rn(a)!=b for a,b in zip(sums,xv,strict=True)):
        raise ArithmeticError("captured injection disagrees with exact RN-even")
    if any(abs(a)>64*(1<<149) for a in sums+xv):
        raise OverflowError("injection magnitude")
    primary=[bounds(n,OPERAND_RADIUS,False) for n in sums]
    native=[(n//UNIT-16,-(-n//UNIT)+16) for n in xv]
    stats=[]
    for r in RADII:
        for rounded in (False,True):
            intervals=[bounds(n,r,rounded) for n in sums]
            bad_primary=bad_native=max_excess_primary=max_excess_native=max_width=0
            for (lo,hi),(a,b),(c,d) in zip(intervals,primary,native,strict=True):
                ep=max(0,a-lo,hi-b)
                en=max(0,c-lo,hi-d)
                bad_primary+=int(ep>0)
                bad_native+=int(en>0)
                max_excess_primary=max(max_excess_primary,ep)
                max_excess_native=max(max_excess_native,en)
                max_width=max(max_width,hi-lo)
            stats.append({"operand_radius_grid":r,"addition":"rn_even" if rounded else "ideal_real",
                "contained_in_primary":bad_primary==0,"outside_primary_coordinates":bad_primary,
                "maximum_primary_excess_grid":max_excess_primary,
                "contained_in_native_center_box":bad_native==0,"outside_native_center_coordinates":bad_native,
                "maximum_native_excess_grid":max_excess_native,"maximum_image_width_grid":max_width})
    meta={"schema":"cert-dyn-27-bridge-v1","operand_radius_grid":OPERAND_RADIUS,
          "sum_radius_grid":2*OPERAND_RADIUS,"primary_addition":"ideal_real",
          "left_operand_sha256":sha_array(h),"right_operand_sha256":sha_array(l),
          "native_injection_sha256":sha_array(x),"coordinate_count":len(sums),
          "native_rn_even_parity":True,
          "exact_sum_differs_from_native_coordinates":sum(a!=b for a,b in zip(sums,xv,strict=True)),
          "maximum_center_rounding_error_grid_ceil":max(-(-abs(a-b)//UNIT) for a,b in zip(sums,xv,strict=True)),
          "diagnostics":stats}
    lo,hi=zip(*primary)
    return (torch.tensor(lo,dtype=torch.int64).reshape(shape),
            torch.tensor(hi,dtype=torch.int64).reshape(shape)),meta

def self_test():
    gen=random.Random(20261208)
    sums=0
    for _ in range(512):
        a,b=(decode(gen.getrandbits(32)&0xfeffffff) for _ in range(2))
        n=a+b
        if abs(n)<=MAX_FINITE:
            assert rn(n)==oracle(n)
            sums+=1
    ties=0
    for b in (0,1,2,0x7ffffe,0x7fffff,0x800000,0xffffff,0x3f7fffff,0x3f800000,0x3f800001,0x40000000,0x7f7ffffe):
        a,c=decode(b),decode(b+1)
        if (a+c)%2: continue
        for sign in (-1,1):
            m=sign*((a+c)//2)
            assert rn(m)==oracle(m)
            ties+=1
    endpoint_checks=mutations=0
    for _ in range(128):
        a,b=(decode((gen.getrandbits(32)&0x807fffff)|e) for e in (0x3f000000,0x40000000))
        n=a+b
        for r in RADII:
            lo,hi=bounds(n,r,False)
            rl,ru=bounds(n,r,True)
            for j in (-1,0,1):
                for k in (-1,0,1):
                    v=n+(j+k)*r*UNIT
                    assert lo*UNIT<=v<=hi*UNIT
                    assert rl*UNIT<=oracle(v)<=ru*UNIT
                    endpoint_checks+=2
            assert (lo+1)*UNIT>n-2*r*UNIT
            assert (hi-1)*UNIT<n+2*r*UNIT
            mutations+=2
    for b in (0x7f800000,0xff800000,0x7fc00000):
        try: decode(b)
        except ValueError: pass
        else: raise AssertionError("nonfinite accepted")
    try: rn(MAX_FINITE+(1<<252))
    except OverflowError: pass
    else: raise AssertionError("overflow accepted")
    return {"schema":"cert-dyn-27-python-injection-audit-v1",
            "finite_sum_checks":sums,"tie_checks":ties,"endpoint_checks":endpoint_checks,
            "inward_mutations_rejected":mutations,"nonfinite_rejected":3,"overflow_rejected":1}

if __name__=="__main__":
    print(json.dumps(self_test(),sort_keys=True))
