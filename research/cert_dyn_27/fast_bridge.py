"""Same exact bridge, with bounded int64 vectorized grid comparisons.

Decode and round binary32 dyadics with Python integers. Only after
proving a magnitude bound do we store grid endpoints in numpy int64.
The output metadata and integer endpoints match injection.bridge.
"""
import hashlib
import numpy as np

UNIT=1<<119
OPERAND_RADIUS=8
RADII=(0,1,2,4,8,16)

def decode(bits):
    e=(bits>>23)&255
    f=bits&0x7fffff
    if e==255:
        raise ValueError("nonfinite binary32")
    n=f if e==0 else ((1<<23)+f)<<(e-1)
    return -n if bits>>31 else n

MAX_FINITE=decode(0x7f7fffff)

def rn(n):
    a=abs(n)
    shift=max(0,a.bit_length()-24)
    q=a>>shift
    rem=a-(q<<shift)
    step=1<<shift
    q+=int(2*rem>step or (2*rem==step and q&1))
    y=q<<shift
    if y>MAX_FINITE:
        raise OverflowError("rounded injection overflow")
    return -y if n<0 else y

def decode_array(a):
    if a.shape!=(97,512) or a.dtype.str!="<f4" or not np.isfinite(a).all():
        raise ValueError("operand shape/dtype/domain")
    a=np.ascontiguousarray(a,dtype="<f4")
    return [decode(b) for b in a.view("<u4").reshape(-1).tolist()]

def grid_pair(values):
    # Inputs have already passed the magnitude gate. Grid endpoints
    # are at most 2^36+64 in magnitude, so vectorized differences fit.
    return (np.fromiter((n//UNIT for n in values),dtype=np.int64,count=len(values)),
            np.fromiter((-(-n//UNIT) for n in values),dtype=np.int64,count=len(values)))

def compare(lo,hi,primary,native,r,mode):
    ep=np.maximum(0,np.maximum(primary[0]-lo,hi-primary[1]))
    en=np.maximum(0,np.maximum(native[0]-lo,hi-native[1]))
    p=int(np.count_nonzero(ep));n=int(np.count_nonzero(en))
    return {"operand_radius_grid":r,"addition":mode,"contained_in_primary":p==0,
            "outside_primary_coordinates":p,"maximum_primary_excess_grid":int(ep.max()),
            "contained_in_native_center_box":n==0,"outside_native_center_coordinates":n,
            "maximum_native_excess_grid":int(en.max()),"maximum_image_width_grid":int((hi-lo).max())}

def bridge_arrays(h,l,x):
    hv,lv,xv=map(decode_array,(h,l,x))
    sums=[a+b for a,b in zip(hv,lv,strict=True)]
    if any(abs(a)>64*(1<<149) for a in sums+xv):
        raise OverflowError("injection magnitude")
    if any(rn(a)!=b for a,b in zip(sums,xv,strict=True)):
        raise ArithmeticError("captured injection disagrees with exact RN-even")
    sl,su=grid_pair(sums);xl,xu=grid_pair(xv)
    primary=sl-2*OPERAND_RADIUS,su+2*OPERAND_RADIUS
    native=xl-16,xu+16
    stats=[]
    for r in RADII:
        stats.append(compare(sl-2*r,su+2*r,primary,native,r,"ideal_real"))
        if r==0:
            rl,ru=xl,xu
        else:
            d=2*r*UNIT
            rl=np.fromiter((rn(n-d)//UNIT for n in sums),dtype=np.int64,count=len(sums))
            ru=np.fromiter((-(-rn(n+d)//UNIT) for n in sums),dtype=np.int64,count=len(sums))
        stats.append(compare(rl,ru,primary,native,r,"rn_even"))
    digest=lambda a:hashlib.sha256(np.ascontiguousarray(a,dtype="<f4").tobytes()).hexdigest()
    meta={"schema":"cert-dyn-27-bridge-v1","operand_radius_grid":OPERAND_RADIUS,
          "sum_radius_grid":2*OPERAND_RADIUS,"primary_addition":"ideal_real",
          "left_operand_sha256":digest(h),"right_operand_sha256":digest(l),
          "native_injection_sha256":digest(x),"coordinate_count":len(sums),
          "native_rn_even_parity":True,
          "exact_sum_differs_from_native_coordinates":sum(a!=b for a,b in zip(sums,xv,strict=True)),
          "maximum_center_rounding_error_grid_ceil":max(-(-abs(a-b)//UNIT) for a,b in zip(sums,xv,strict=True)),
          "diagnostics":stats}
    return tuple(a.reshape(97,512) for a in primary),meta

def bridge(h,l,x):
    import torch
    def array(v):
        if v.dtype!=torch.float32:
            raise ValueError("operand dtype")
        return v.detach().cpu().contiguous().numpy().astype("<f4",copy=False)
    box,meta=bridge_arrays(*map(array,(h,l,x)))
    return tuple(torch.from_numpy(a.copy()) for a in box),meta

# Discrete operand diagnostics. The source domain here is restricted to
# finite representable binary32 values, as opposed to real operands.
def down_positive(n):
    shift=max(0,n.bit_length()-24)
    return (n>>shift)<<shift

def up_positive(n):
    shift=max(0,n.bit_length()-24)
    step=1<<shift
    return ((n+step-1)>>shift)<<shift

def floor_fp(n):
    return down_positive(n) if n>=0 else -up_positive(-n)

def ceil_fp(n):
    return up_positive(n) if n>=0 else -down_positive(-n)

def discrete_arrays(h,l,x):
    hv,lv,xv=map(decode_array,(h,l,x))
    sums=[a+b for a,b in zip(hv,lv,strict=True)]
    if any(abs(a)>64*(1<<149) for a in hv+lv+sums+xv):
        raise OverflowError("discrete injection magnitude")
    if any(rn(a)!=b for a,b in zip(sums,xv,strict=True)):
        raise ArithmeticError("captured injection disagrees with exact RN-even")
    sl,su=grid_pair(sums);xl,xu=grid_pair(xv)
    primary=sl-16,su+16
    native=xl-16,xu+16
    stats=[]
    for r in RADII:
        d=r*UNIT
        lmin=[ceil_fp(a-d) for a in hv];lmax=[floor_fp(a+d) for a in hv]
        rmin=[ceil_fp(b-d) for b in lv];rmax=[floor_fp(b+d) for b in lv]
        assert all(a<=v<=b for a,v,b in zip(lmin,hv,lmax,strict=True))
        assert all(a<=v<=b for a,v,b in zip(rmin,lv,rmax,strict=True))
        yl=[rn(a+b) for a,b in zip(lmin,rmin,strict=True)]
        yu=[rn(a+b) for a,b in zip(lmax,rmax,strict=True)]
        assert all(a<=v<=b for a,v,b in zip(yl,xv,yu,strict=True))
        lo,hi=grid_pair(yl)[0],grid_pair(yu)[1]
        info=compare(lo,hi,primary,native,r,"rn_even_fp32_operands")
        info.update(left_movable_coordinates=sum(a!=b for a,b in zip(lmin,lmax,strict=True)),
                    right_movable_coordinates=sum(a!=b for a,b in zip(rmin,rmax,strict=True)),
                    rounded_movable_coordinates=sum(a!=b for a,b in zip(yl,yu,strict=True)),
                    maximum_rounded_span_grid_ceil=max(-(-(b-a)//UNIT) for a,b in zip(yl,yu,strict=True)))
        stats.append(info)
    return stats

def self_test():
    """Independent scalar-reference audit for the vectorized comparisons
    and ordered-bit search checks for the restricted FP32 lattice."""
    import random
    import injection as ref
    g=np.random.default_rng(20261208)
    h=(g.integers(-65536,65537,(97,512),dtype=np.int32)/8192).astype("<f4")
    l=(g.integers(-65536,65537,(97,512),dtype=np.int32)/8192).astype("<f4")
    # Include rounded cancellation, binade boundaries, ties and subnormals.
    h.reshape(-1)[:10]=np.array([1.,-1.,2.,-2.,2**-126,-2**-126,2**-149,-2**-149,1.,-1.],dtype="<f4")
    l.reshape(-1)[:10]=np.array([2**-24,-2**-24,-2**-24,2**-24,-2**-149,2**-149,2**-149,-2**-149,-1.,1.],dtype="<f4")
    x=np.add(h,l,dtype=np.float32)
    box,meta=bridge_arrays(h,l,x)
    hv,lv,xv=map(decode_array,(h,l,x))
    sums=[a+b for a,b in zip(hv,lv,strict=True)]
    primary=[ref.bounds(n,8,False) for n in sums]
    native=[(n//UNIT-16,-(-n//UNIT)+16) for n in xv]
    assert box[0].reshape(-1).tolist()==[a for a,b in primary]
    assert box[1].reshape(-1).tolist()==[b for a,b in primary]
    for r in RADII:
        for rounded in (False,True):
            intervals=[ref.bounds(n,r,rounded) for n in sums]
            ep=[max(0,a-lo,hi-b) for (lo,hi),(a,b) in zip(intervals,primary,strict=True)]
            en=[max(0,a-lo,hi-b) for (lo,hi),(a,b) in zip(intervals,native,strict=True)]
            expected={"operand_radius_grid":r,"addition":"rn_even" if rounded else "ideal_real",
                "contained_in_primary":not any(ep),"outside_primary_coordinates":sum(v>0 for v in ep),
                "maximum_primary_excess_grid":max(ep),"contained_in_native_center_box":not any(en),
                "outside_native_center_coordinates":sum(v>0 for v in en),"maximum_native_excess_grid":max(en),
                "maximum_image_width_grid":max(b-a for a,b in intervals)}
            assert expected==meta["diagnostics"][2*RADII.index(r)+int(rounded)]
    # Independent exact ordered-bit floor/ceil oracle, positive side;
    # reverse signs for the negative side.
    def directed(n,upper):
        a=abs(n)
        lo,hi=0,0x7f7fffff
        while lo<hi:
            m=(lo+hi+1)//2
            if ref.decode(m)<=a:
                lo=m
            else:
                hi=m-1
        u=ref.decode(lo)
        if u<a and (upper==(n>=0)):
            u=ref.decode(lo+1)
        return -u if n<0 else u
    gen=random.Random(20261208)
    checked=0
    for k in range(512):
        n=ref.decode(gen.getrandbits(32)&0xfeffffff)
        n+=gen.randrange(-16,17)*UNIT
        if abs(n)>ref.MAX_FINITE:
            continue
        assert floor_fp(n)==directed(n,False)
        assert ceil_fp(n)==directed(n,True)
        assert rn(n)==ref.oracle(n)
        checked+=1
    return {"schema":"cert-dyn-27-fast-bridge-audit-v1","vectorized_reference_coordinates":len(sums),
            "reference_diagnostic_rows":12,"directed_lattice_checks":2*checked,
            "nearest_even_checks":checked}

if __name__=="__main__":
    import json
    print(json.dumps(self_test(),sort_keys=True))
