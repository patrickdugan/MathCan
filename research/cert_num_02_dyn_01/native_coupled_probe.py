"""Pointwise coupled H/L derivative diagnostic for the pinned BPD TRM.

The two projected coordinates do not form a proved invariant subsystem.
The full tangent is retained for the leakage measurement; no region-level
contraction claim follows from a pointwise derivative.
"""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import sys
import time

SHA = "932b5e0df4e90021c21a064d4e716154086c46fda7afa676ea294484a30e38c3"
SOURCE = "d93fb15ec5d9e87caefb5a7c8c983d982ef08e6c"
BOARD = "53..7....6..195....98....6.8...6...34..8.3..17...2...6.6....28....419..5....8..79"

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    args=ap.parse_args()
    assert len(BOARD)==81
    h=hashlib.sha256()
    with args.checkpoint.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    if h.hexdigest()!=SHA:
        raise ValueError("checkpoint hash")
    sys.path.insert(0,str(args.source_root.resolve()))
    import torch
    from torch.nn.attention import sdpa_kernel, SDPBackend
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM, encode_questions
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    sd=torch.load(args.checkpoint,map_location="cpu",weights_only=True)
    model=PureSudokuTRM.from_state_dict(sd,dtype=torch.float32).eval()
    model.requires_grad_(False)
    del sd
    model.h_cycles=1
    start=time.monotonic()
    with torch.no_grad():
        emb=model.encode_inputs(encode_questions([BOARD],"cpu"))
        initial=torch.stack(model.init_states(1))
    def cycle(z):
        zh,zl=z[0],z[1]
        for _ in range(model.l_cycles):
            zl=model.run_l_level(zl,zh+emb)
        zh=model.run_l_level(zh,zl)
        return torch.stack((zh,zl))
    with torch.no_grad():
        default=cycle(initial)
    with sdpa_kernel(SDPBackend.MATH),torch.no_grad():
        center=cycle(initial)
        native=torch.stack(model.act_step(initial[0],initial[1],emb))
        parity=float((native-center).abs().max())
        if parity!=0:
            raise RuntimeError(f"source one-H-cycle parity: {parity}")
        backend_delta=float((default-center).abs().max())
        # Gate only gross backend mismatches; both are FP32 floating proposals.
        if not torch.isfinite(center).all() or backend_delta>1e-3:
            raise RuntimeError(f"backend parity: {backend_delta}")
        indices=[(0,0,model.puzzle_emb_len,0),(1,0,model.puzzle_emb_len,0)]
        columns=[]
        projected=[]
        epsilon=2**-8
        for coord in indices:
            tangent=torch.zeros_like(center)
            tangent[coord]=1
            _,jvp=torch.func.jvp(cycle,(center,),(tangent,))
            fd=(cycle(center+epsilon*tangent)-cycle(center-epsilon*tangent))/(2*epsilon)
            if not torch.isfinite(jvp).all() or not torch.isfinite(fd).all():
                raise RuntimeError("nonfinite tangent")
            total=float(torch.linalg.vector_norm(jvp.double()))
            projected_column=[float(jvp[idx]) for idx in indices]
            remainder=jvp.clone()
            for idx in indices: remainder[idx]=0
            off=float(torch.linalg.vector_norm(remainder.double()))
            err=float(torch.linalg.vector_norm((jvp-fd).double()))
            projected.append(projected_column)
            columns.append({"coordinate":list(coord),"full_tangent_l2":total,
                            "off_plane_l2":off,"off_plane_fraction":None if total==0 else off/total,
                            "central_fd_l2_error":err,
                            "central_fd_relative_error":None if total==0 else err/total})
        mat=[[projected[j][i] for j in range(2)] for i in range(2)]
        print(json.dumps({"source_commit":SOURCE,"checkpoint_sha256":SHA,"board":BOARD,
             "center":"after first native H cycle","mapping":"one coupled H cycle, all L updates and H update",
             "state_shape":list(center.shape),"state_dimension":center.numel(),
             "source_cycle_parity_max_abs":parity,"default_math_attention_max_abs":backend_delta,
             "dtype":"float32","attention_backend":"math","central_fd_epsilon":epsilon,
             "projected_jacobian":mat,"columns":columns,
             "all_off_plane_nonzero":all(x["off_plane_l2"]>0 for x in columns),
             "elapsed_seconds":time.monotonic()-start,
             "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
             "scope":"pointwise diagnostic only, no whole-region or invariant-subspace certificate"},
            indent=2))
if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
