"""Exact Lyapunov certificates for frozen principal subblocks of real TRM weights.

This is a weight-level probe, not a certificate of attention, normalization,
closed-loop H/L dynamics, or actual model attractors. Requires a trusted,
hash-pinned checkpoint, loaded with torch.load(weights_only=True).
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import resource

SHA = "932b5e0df4e90021c21a064d4e716154086c46fda7afa676ea294484a30e38c3"
PREFIX = "_orig_mod.model.inner.L_level.layers."

def mv(A, x):
    return [sum(a*b for a,b in zip(r,x,strict=True)) for r in A]

def mm(A,B):
    return [mv(list(zip(*B)),r) for r in A]

def tr(A):
    return list(zip(*A))

def sub(A,B):
    return [[a-b for a,b in zip(r,s,strict=True)] for r,s in zip(A,B,strict=True)]

def solve(A,b):
    rows = [list(map(Q,r))+[Q(v)] for r,v in zip(A,b,strict=True)]
    n=len(rows)
    for j in range(n):
        k=next((i for i in range(j,n) if rows[i][j]),None)
        if k is None: return None
        rows[j],rows[k]=rows[k],rows[j]
        v=rows[j][j]
        rows[j]=[a/v for a in rows[j]]
        for i in range(n):
            if i!=j:
                v=rows[i][j]
                rows[i]=[a-v*c for a,c in zip(rows[i],rows[j],strict=True)]
    return [r[-1] for r in rows]

def check(A,P):
    if P[0][1]!=P[1][0] or P[0][0]<=0 or P[0][0]*P[1][1]-P[0][1]**2<=0:
        return None
    I=[[Q(1),Q(0)],[Q(0),Q(1)]]
    if sub(P,mm(mm(tr(A),P),A)) != I: return None
    upper=max(sum(abs(v) for v in r) for r in P)
    if upper<1: return None
    # P - A^T P A = I and P <= upper I imply
    # A^T P A <= (1-1/upper)P. Exact SPD of P is checked.
    return 1-1/upper

def certify(A):
    a,b=A[0]; c,d=A[1]
    v=solve([[1-a*a,-2*a*c,-c*c],
             [-a*b,1-a*d-b*c,-c*d],
             [-b*b,-2*b*d,1-d*d]],[1,0,1])
    if v is None: return None
    p,r,s=v
    P=[[p,r],[r,s]]
    q=check(A,P)
    return None if q is None else (P,q)

def weighted_possible(A):
    # Positive diagonal scaling of |A| has row sums <1 iff
    # both diagonal entries <1 and product of off-diagonals
    # is strictly less than product of diagonal slacks.
    a,b=map(abs,A[0]); c,d=map(abs,A[1])
    return a<1 and d<1 and b*c<(1-a)*(1-d)

def self_test():
    A=[[Q(6,5),Q(6,5)],[Q(-3,5),Q(0)]]
    P,q=certify(A)
    assert 0<=q<1 and not weighted_possible(A)
    assert check(A,[[P[0][0]+1,P[0][1]],P[1]]) is None
    assert certify([[Q(2),Q(0)],[Q(0),Q(1,2)]]) is None

def file_hash(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for chunk in iter(lambda:f.read(1<<20),b""):
            h.update(chunk)
    return h.hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path,nargs="?")
    args=ap.parse_args()
    self_test()
    if args.checkpoint is None:
        print("self-test passed; no native checkpoint")
        return
    if file_hash(args.checkpoint)!=SHA:
        raise ValueError("checkpoint custody mismatch")
    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    sd=torch.load(args.checkpoint,map_location="cpu",weights_only=True)
    if PREFIX+"0.self_attn.o_proj.weight" not in sd and "model" in sd: sd=sd["model"]
    rows=[]
    for layer in (0,1):
        key=PREFIX+str(layer)+".self_attn.o_proj.weight"
        raw=sd[key]
        W=raw.float().detach().cpu()
        if W.shape!=(512,512) or not bool(torch.isfinite(W).all()):
            raise ValueError("unexpected weights")
        # No data-dependent pair selection, first 32 disjoint pairs per layer.
        for i in range(0,64,2):
            A=[[Q(float(W[j,k])) for k in (i,i+1)] for j in (i,i+1)]
            norm=max(sum(abs(v) for v in r) for r in A)
            result=certify(A)
            rec={"key":key,"coordinates":[i,i+1],"dtype":str(raw.dtype),
                 "A":[[str(x) for x in r] for r in A],
                 "inf_norm":str(norm),"weighted_inf_possible":weighted_possible(A),
                 "accepted":result is not None}
            if result is not None:
                P,q=result
                assert check(A,[[P[0][0]+1,P[0][1]],P[1]]) is None
                rec.update(P=[[str(v) for v in r] for r in P],q_squared=str(q))
            rows.append(rec)
    print(json.dumps({"checkpoint_sha256":SHA,"scope":"exact dyadic FP32 principal subblocks; no full recurrent claim",
          "pairs":len(rows),"accepted":sum(r["accepted"] for r in rows),
          "plain_inf_contracts":sum(Q(r["inf_norm"])<1 for r in rows),
          "quadratic_only_vs_weighted":sum(r["accepted"] and not r["weighted_inf_possible"] for r in rows),
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "rows":rows},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
