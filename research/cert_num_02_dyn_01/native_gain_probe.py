"""Pointwise block-gain and precision diagnostic for the pinned BPD TRM.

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
        # Original plane; complete derivative vectors retained. Construct two
        # complementary directions from the leaked tangents at the same center.
        def norm(x):
            return float(torch.linalg.vector_norm(x.double()))
        def jvp(direction):
            _, result = torch.func.jvp(cycle,(center,),(direction,))
            if not torch.isfinite(result).all():
                raise RuntimeError("nonfinite derivative")
            return result
        def drop_plane(z):
            out=z.clone()
            for idx in indices:
                out[idx]=0
            return out
        basis=[]
        outputs=[]
        for coord in indices:
            t=torch.zeros_like(center)
            t[coord]=1
            basis.append(t)
            outputs.append(jvp(t))
        complement=[]
        for out in outputs:
            v=drop_plane(out).double()
            for q in complement:
                v=v-(v*q.double()).sum()*q.double()
            nv=norm(v)
            if nv<1e-12:
                raise RuntimeError("degenerate leakage basis")
            complement.append((v/nv).float())
        basis.extend(complement)
        outputs.extend(jvp(t) for t in complement)
        B=torch.stack([t.flatten().double() for t in basis],dim=1)
        orth_error=float((B.T@B-torch.eye(4,dtype=torch.float64)).abs().max())
        if orth_error>1e-5:
            raise RuntimeError("basis orthogonality")
        fd_rows=[]
        for j in range(2):
            row=[]
            for exp in (-2,-4,-6,-8,-10):
                eps=2.0**exp
                fd=(cycle(center+eps*basis[j])-cycle(center-eps*basis[j]))/(2*eps)
                if not torch.isfinite(fd).all():
                    raise RuntimeError("nonfinite finite difference")
                err=norm(fd-outputs[j])
                row.append({"epsilon":eps,"relative_error":err/max(norm(outputs[j]),1e-30),
                    "absolute_error_l2":err})
            fd_rows.append({"coordinate":list(indices[j]),"sweep":row,
                            "best":min(row,key=lambda r:r["relative_error"])})
        # Pointwise block operator estimates on the sampled four-column span.
        # The Q input span is two directions only, not the full complement.
        P=torch.tensor([[float(o[idx]) for o in outputs] for idx in indices],dtype=torch.float64)
        Q=torch.stack([drop_plane(o).flatten().double() for o in outputs],dim=1)
        def op(M):
            return float(torch.linalg.svdvals(M)[0])
        gains=[[op(P[:,:2]),op(P[:,2:])],[op(Q[:,:2]),op(Q[:,2:])]]
        rho=float(torch.linalg.eigvals(torch.tensor(gains,dtype=torch.float64)).abs().max())
        print(json.dumps({"source_commit":SOURCE,"checkpoint_sha256":SHA,"board":BOARD,
             "state_dimension":center.numel(),"source_cycle_parity_max_abs":parity,
             "default_math_attention_max_abs":backend_delta,
             "input_basis_orthogonality_error":orth_error,
             "sampled_block_operator_estimates":gains,
             "sampled_nonnegative_gain_spectral_radius":rho,
             "pointwise_selected_plane_l2_contracts":gains[0][0]<1,
             "finite_difference_sweeps":fd_rows,
             "elapsed_seconds":time.monotonic()-start,
             "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
             "scope":"FP32 JVP point diagnostics; Q input restricted to two leaked directions; not certified full-block upper bounds or region-level bounds"},
             indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
