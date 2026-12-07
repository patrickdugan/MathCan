# IX-QFT-15: Backward observable-jet transport

CPU-only development pilot stacked on MathCan `601fbbbfd770f97b4b2610532a904bafe9830fac` (IX-QFT-14). The discrete target is the radius-two leading Moyal correction on 128 midpoint insertion nodes of a velocity-Verlet trajectory, dt=1/64. This is the same target as IX-QFT-12 through IX-QFT-14. The benchmark does not estimate the Moyal remainder, spatial tail, quantum-reference error, or continuous-time discretization error. The frozen development protocol follows smoke tests; it is not an external preregistration.

## Exact backward chain rule

For a scalar suffix observable A at the output of an elementary map F, denote its gradient, Hessian and third derivative by g,H,T, and derivatives of F by J,K,L. For A composed with F,

```
g'_i = sum_a g_a J_ai
H'_ij = sum_ab H_ab J_ai J_bj + sum_a g_a K_aij
T'_ijk = sum_abc T_abc J_ai J_bj J_ck
       + sum_ab H_ab (K_aij J_bk + K_aik J_bj + K_ajk J_bi)
       + sum_a g_a L_aijk.
```

Velocity-Verlet alternates linear drifts and position-only kicks. In a kick of duration h the only nonlinear entries are K[p_a,x_a,x_a]=-6 h lambda x_a and L[p_a,x_a,x_a,x_a]=-6 h lambda. The sparse Jacobian updates the x covector coordinates by adding a tridiagonal combination of the p coordinates (drift updates p by adding h*x). In-place axis-wise contraction is valid because the source and target coordinate sets are disjoint for each shear. After a kick's linear pullback, H'[p_a,b] equals (old H J)[p_a,b], and g'[p_a]=g[p_a]. These supply the curvature terms. The symmetric implementation decomposes the map into commuting elementary one-coordinate shears and updates the highest multiplicity of each changed coordinate first, preserving old entries until all consumers use them. It retains dense storage. Terminal coordinate jets are initialized as g=e_xj or e_pj, H=T=0; only two coordinate sweeps are needed. Chain rule produces all seven observable third derivatives from their pure insertion-momentum derivatives.

Adjacent half-kicks fuse into one full kick at an intermediate position. At the integer insertion node, pure momentum derivatives are unchanged by a position-only kick because its momentum displacement depends only on fixed position. This permits reading pure momentum diagonals before the fused kick; terminal and initial endpoints are included in independent checks. No truncation or low-rank approximation of the tensors. The returned coordinate array assumes sorted unique aligned insertion nodes in [0,steps].

## Benchmark results

**Both solvers fail the >=2x gate on all primary workloads.** Median paired forward/alternative time ratios for complete 128-node integrals; each primary or small-chain control has four panels of four roots. The 25-mode scaling control has two panels of two roots. Same roots within each timing panel, independent scrambles across panels, rotating arm order; full sampling, trajectory, derivatives and per-root reduction included. Common JIT warmup excluded. The forward baseline shares one classical path across insertion nodes exactly as IX-QFT-12; fresh audit outputs match that pinned evaluator bit-for-bit. Timing ratios are machine-specific, descriptive, and not confidence intervals.

| N | lambda | t | Dense speedup | Symmetric speedup | Dense g/H/T bytes per scalar sweep |
|---:|---:|---:|---:|---:|---:|
|3|.20|4|5.2362|4.6235|2064|
|5|.20|4|4.5000|3.7148|8880|
|9|.20|4|1.4813|1.1868|49392|
|13|.15|4|.6791|.5448|146224|
|13|.20|8|.6763|.5403|146224|
|17|.15|8|.3792|.3131|323952|
|25|.15|8|.1742|.1418|1020400|

Both variants store 8(d+d^2+d^3) bytes for g/H/T of one terminal coordinate (d=2N), plus path, outputs and temporaries; the two coordinate sweeps run serially. Full tensor storage is cubic. Sparse shears cost O(d^3) per step; with K nodes, radius-two fixed insertion-site count r and S steps, the repeated forward solver costs O(K r S N), whereas the backward solver costs O(S N^3) plus node extraction and path. The small-chain speedup comes from avoiding repeated suffix propagation. Symmetry-aware scattered writes were slower in all recorded primary/complete-integral panels by median ratio. For 1/8/32-node queries on the 9,13,17 mode cases, the dense solver ratios were respectively .155/.166/.417, .048/.064/.190 and .028/.037/.108; neither backward variant wins any sparse-node case. Memory and operation counts refer to these explicit implementations, not lower bounds on all possible backward algorithms.

## Reproduce

From MathCan/QFT with IX-QFT-06 and IX-QFT-12 present:

```
cd IX-QFT-15
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python run.py
# After a successful rerun set receipts/exit to 0 and rerun verify.py.
```

Python, NumPy, SciPy, Numba required. `run.py` verifies three inherited Git blob pins and reproduces benchmark plus independent full-grid coordinate audits. `verify.py` replays 1,765 checks, including archived panel budgets, timing ratios, seed uniqueness, source hashes, 189,532 reported pointwise observable comparisons, 51,480 reported coordinate comparisons, fresh sparse/endpoints (3,024 new pointwise comparisons), and independent mixed directional derivatives for generic cubic Taylor polynomials composed with kick and drift. The latter compare a direct polynomial coefficient expansion with dense and symmetric pullbacks, with maximum absolute discrepancies 8.53e-14 and 9.95e-14. Maximum archived main 128-node scaled discrepancy 3.94e-14, including sparse panels 9.15e-14; max absolute 9.09e-13, coordinate scaled 2.75e-14. Fresh pointwise absolute error max 3.38e-14. Fresh harmonic-zero and exact legacy comparisons pass. 53 matched panels = 159 timed arm evaluations, 60 distinct benchmark/audit seeds. Local benchmark elapsed 24.95 s including 11.38 s warmup; peak RSS 359636 KiB (~351 MiB), including process, Numba and all arrays, not per-solver allocation measurement. No GPU/QPU. Raw receipts store panel means, max magnitudes, per-observable error maxima, elapsed timings and coordinate audit summaries; full node-level arrays are regenerated by the run, not archived. Replaying a receipt is not an independent rerun of every expensive panel. All numerical gates pass except the prechosen speedup advancement gate. No Lean formalization or quantum reference, no hosted CI claimed.

## Follow-up: locality-restricted backward windows

Exploit the measured small-chain speedups with a fixed-radius classical window and full conditional time integration. Separate two errors: (1) changing the initial-state/dynamical window, measured against the full finite-chain forward reference on paired roots; (2) numerical backward-vs-forward jet equivalence inside the identical window. Retain all five radius-two insertion sites when possible and test windows of five, seven, nine and thirteen modes, include a larger buffer control, matched costs and independently replicated sampling variance. Long-time spatial error may dominate. A later tensor compression attempt should report approximation and memory errors separately. No new window experiment claimed here.
