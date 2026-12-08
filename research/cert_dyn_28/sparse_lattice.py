"""Exact sparse image of independent *representable* binary32 operands.

Domain: each operand coordinate is a finite binary32 value lying within
2^-30 of its captured value. Use RN-even addition, then ideal-real
transformer blocks. No claim about rounding inside the transformer.
"""
import hashlib
import json
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"cert_dyn_27"))
from fast_bridge import UNIT,decode_array,rn,grid_pair,floor_fp,ceil_fp,compare,discrete_arrays

OPERAND_RADIUS=1

def bridge_arrays(h,l,x):
    hv,lv,xv=map(decode_array,(h,l,x))
    sums=[a+b for a,b in zip(hv,lv,strict=True)]
    if any(abs(a)>64*(1<<149) for a in hv+lv+sums+xv):
        raise OverflowError("bounded sparse injection domain")
    if any(rn(a)!=b for a,b in zip(sums,xv,strict=True)):
        raise ArithmeticError("native addition center parity")
    d=OPERAND_RADIUS*UNIT
    left_lo=[ceil_fp(a-d) for a in hv]
    left_hi=[floor_fp(a+d) for a in hv]
    right_lo=[ceil_fp(a-d) for a in lv]
    right_hi=[floor_fp(a+d) for a in lv]
    for values,lo,hi in ((hv,left_lo,left_hi),(lv,right_lo,right_hi)):
        if any(not a-d<=u<=a<=v<=a+d for a,u,v in zip(values,lo,hi,strict=True)):
            raise ArithmeticError("directed lattice endpoints")
    yl=[rn(a+b) for a,b in zip(left_lo,right_lo,strict=True)]
    yu=[rn(a+b) for a,b in zip(left_hi,right_hi,strict=True)]
    if any(not a<=b<=c for a,b,c in zip(yl,xv,yu,strict=True)):
        raise ArithmeticError("center excluded")
    lo,hi=grid_pair(yl)[0],grid_pair(yu)[1]
    sl,su=grid_pair(sums);xl,xu=grid_pair(xv)
    diagnostic=compare(lo,hi,(sl-16,su+16),(xl-16,xu+16),OPERAND_RADIUS,
                       "rn_even_fp32_operands")
    diagnostic.update(left_movable_coordinates=sum(a!=b for a,b in zip(left_lo,left_hi,strict=True)),
        right_movable_coordinates=sum(a!=b for a,b in zip(right_lo,right_hi,strict=True)),
        rounded_movable_coordinates=sum(a!=b for a,b in zip(yl,yu,strict=True)),
        maximum_rounded_span_grid_ceil=max(-(-(b-a)//UNIT) for a,b in zip(yl,yu,strict=True)))
    digest=lambda a:hashlib.sha256(np.ascontiguousarray(a,dtype="<f4").tobytes()).hexdigest()
    meta={"schema":"cert-dyn-28-lattice-v1","primary_addition":"rn_even_fp32_operands",
          "operand_domain":"finite_binary32_within_real_radius",
          "operand_radius_grid":OPERAND_RADIUS,"coordinate_count":len(sums),
          "native_rn_even_parity":True,"native_center_contained":True,
          "left_operand_sha256":digest(h),"right_operand_sha256":digest(l),
          "native_injection_sha256":digest(x),"diagnostic":diagnostic}
    return (lo.reshape(97,512),hi.reshape(97,512)),meta

def bridge(h,l,x):
    import torch
    def array(v):
        if v.dtype!=torch.float32: raise ValueError("operand dtype")
        return v.detach().cpu().contiguous().numpy().astype("<f4",copy=False)
    box,meta=bridge_arrays(*map(array,(h,l,x)))
    return tuple(torch.from_numpy(a.copy()) for a in box),meta

def self_test():
    # Exact dyadic fixtures, including small operands that cross a rounding
    # midpoint even when their partner cannot move.
    import injection as ref
    g=np.random.default_rng(20261208)
    h=(g.integers(-65536,65537,(97,512),dtype=np.int32)/8192).astype("<f4")
    l=(g.integers(-65536,65537,(97,512),dtype=np.int32)/8192).astype("<f4")
    h.reshape(-1)[:8]=np.array([1.,-1.,2.,-2.,2**-126,-2**-126,2**-149,-2**-149],dtype="<f4")
    l.reshape(-1)[:8]=np.array([2**-24,-2**-24,-2**-24,2**-24,-2**-149,2**-149,2**-149,-2**-149],dtype="<f4")
    x=np.add(h,l,dtype=np.float32)
    (lo,hi),meta=bridge_arrays(h,l,x)
    expected=next(t for t in discrete_arrays(h,l,x) if t["operand_radius_grid"]==OPERAND_RADIUS)
    assert meta["diagnostic"]==expected
    # Independent ordered-bit directed endpoint search; check both exact
    # RN extrema and their integer-grid images on a fixed sampled roster.
    def directed(n,upper):
        a=abs(n);low,high=0,0x7f7fffff
        while low<high:
            m=(low+high+1)//2
            if ref.decode(m)<=a: low=m
            else: high=m-1
        u=ref.decode(low)
        if u<a and (upper==(n>=0)): u=ref.decode(low+1)
        return -u if n<0 else u
    hv,lv=map(decode_array,(h,l))
    checked=0
    for i in sorted(set(range(8))|set(range(0,len(hv),97))):
        a,b=hv[i],lv[i]
        d=OPERAND_RADIUS*UNIT
        lower=ref.oracle(directed(a-d,True)+directed(b-d,True))
        upper=ref.oracle(directed(a+d,False)+directed(b+d,False))
        assert int(lo.reshape(-1)[i])==lower//UNIT
        assert int(hi.reshape(-1)[i])==-(-upper//UNIT)
        checked+=1
    return {"schema":"cert-dyn-28-lattice-audit-v1","coordinates":49664,
            "independent_endpoint_pairs":checked,"diagnostic_parity":True}

if __name__=="__main__":
    print(json.dumps(self_test(),sort_keys=True))
