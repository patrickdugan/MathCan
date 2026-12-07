"""Trajectory-local RMS denominators and full-state multivisit tangents.

Pointwise native FP32 diagnostics plus exact integer lower norm witnesses for
ideal-real RMSNorm on hypothetical pre-normalization tubes. These tubes are
not yet propagated through the other nonlinear operations.
"""
import argparse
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
S=65536
EPS_DEN=100000
RADII=[S//16,S//4,S,4*S]

def ceil_sqrt(n):
    t=math.isqrt(n)
    return t+(t*t<n)

def rms_gain(d,ell,r):
    # sqrt(d)/(sqrt(max(ell-r,0)^2/S^2+d/100000)),
    # rounded upward to the S grid using integer comparisons.
    lower=max(0,ell-r)
    den=EPS_DEN*lower*lower+d*S*S
    num=d*S**4*EPS_DEN
    q=ceil_sqrt((num+den-1)//den)
    assert q*q*den>=num
    assert (q-1)**2*den<num
    return q

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    args=ap.parse_args()
    h=hashlib.sha256()
    with args.checkpoint.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    if h.hexdigest()!=SHA:
        raise ValueError("checkpoint hash")
    sys.path.insert(0,str(args.source_root.resolve()))
    import torch
    from torch.nn.attention import sdpa_kernel, SDPBackend
    import mechinterp.loopscope02.scripts.trm_sudoku as trm
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    sd=torch.load(args.checkpoint,map_location="cpu",weights_only=True)
    model=trm.PureSudokuTRM.from_state_dict(sd,dtype=torch.float32).eval()
    model.requires_grad_(False)
    del sd
    model.h_cycles=1
    start=time.monotonic()
    with torch.no_grad():
        emb=model.encode_inputs(trm.encode_questions([BOARD],"cpu"))
        initial=torch.stack(model.init_states(1))
    def cycle(z):
        zh,zl=z[0],z[1]
        for _ in range(model.l_cycles):
            zl=model.run_l_level(zl,zh+emb)
        zh=model.run_l_level(zh,zl)
        return torch.stack((zh,zl))
    orig=trm.rms_norm
    rows=[]
    visit=0
    def capture(x,*args,**kwargs):
        if not torch.isfinite(x).all():
            raise RuntimeError("nonfinite normalization input")
        if x.dtype!=torch.float32:
            raise RuntimeError("unexpected dtype")
        scaled=torch.floor(x.detach().double().abs()*S)
        d=x.shape[-1]
        if d!=512 or scaled.max().item()>=2**26:
            raise RuntimeError("integer overflow guard")
        k=scaled.to(torch.int64)
        ss=(k*k).sum(dim=-1)
        sq=int(ss.min())
        ell=math.isqrt(sq)
        assert ell*ell<=sq
        rows.append({"visit":visit,"call":len(rows),"d":d,"min_row_square_lower_grid":str(sq),
                     "norm_lower_grid":ell,"radii_grid":RADII,
                     "gain_upper_grid":[rms_gain(d,ell,r) for r in RADII]})
        return orig(x,*args,**kwargs)
    with sdpa_kernel(SDPBackend.MATH),torch.no_grad():
        center=cycle(initial)
        parity=float((center-torch.stack(model.act_step(initial[0],initial[1],emb))).abs().max())
        if parity!=0: raise RuntimeError("source parity")
        states=[center]
        try:
            trm.rms_norm=capture
            for visit in range(1,5):
                states.append(cycle(states[-1]))
        finally:
            trm.rms_norm=orig
        if len(rows)!=4*(model.l_cycles+1)*len(model.layers)*2:
            raise RuntimeError(f"unexpected RMS call count: {len(rows)}")
        coords=[(0,0,model.puzzle_emb_len,0),(1,0,model.puzzle_emb_len,0)]
        basis=[]
        for coord in coords:
            e=torch.zeros_like(center)
            e[coord]=1
            basis.append(e)
        propagated=[e.clone() for e in basis]
        projected=torch.eye(2,dtype=torch.float64)
        results=[]
        def norm(x):
            return float(torch.linalg.vector_norm(x.double()))
        def operator(columns):
            M=torch.stack([x.flatten().double() for x in columns],dim=1)
            return float(torch.linalg.svdvals(M)[0])
        for i in range(4):
            z=states[i]
            independent=[]
            for e in basis:
                value,out=torch.func.jvp(cycle,(z,),(e,))
                if not torch.isfinite(out).all():
                    raise RuntimeError("nonfinite JVP")
                independent.append(out)
            current=torch.tensor([[float(o[idx]) for o in independent] for idx in coords],dtype=torch.float64)
            projected=current@projected
            if i==0:
                propagated=independent
            else:
                propagated=[torch.func.jvp(cycle,(z,),(v,))[1] for v in propagated]
            if not all(torch.isfinite(v).all() for v in propagated):
                raise RuntimeError("nonfinite propagated tangent")
            full_projection=torch.tensor([[float(o[idx]) for o in propagated] for idx in coords],dtype=torch.float64)
            diff=float(torch.linalg.matrix_norm(full_projection-projected,ord=2))
            results.append({"visits":i+1,"center_step_l2":norm(states[i+1]-z),
                            "full_direction_gains":[norm(v) for v in propagated],
                            "full_two_input_operator":operator(propagated),
                            "projected_product_operator":float(torch.linalg.matrix_norm(projected,ord=2)),
                            "actual_projected_operator":float(torch.linalg.matrix_norm(full_projection,ord=2)),
                            "projected_product_error":diff,
                            "one_step_two_input_operator":operator(independent)})
    by_radius=[]
    for j,r in enumerate(RADII):
        vals=[row["gain_upper_grid"][j] for row in rows]
        by_radius.append({"radius":r/S,"max_bound":max(vals)/S,
                          "median_bound":sorted(vals)[len(vals)//2]/S,
                          "calls_below_one":sum(q<S for q in vals),
                          "calls_at_most_one":sum(q<=S for q in vals),
                          "calls":len(vals)})
    print(json.dumps({"checkpoint_sha256":SHA,"source_commit":SOURCE,"board":BOARD,
        "state_dimension":center.numel(),"source_cycle_parity_max_abs":parity,
        "grid":S,"rms_epsilon_ideal":"1/100000","regional_bound_summary":by_radius,
        "normalization_witnesses":rows,"multivisit":results,
        "elapsed_seconds":time.monotonic()-start,
        "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "scope":"FP32 center capture and JVP diagnostics; exact conditional per-RMS ideal-real bounds, no full trajectory tube enclosure or FP32 rounding proof"},indent=2))
if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
