# IX-QFT-01 — phase-space correspondence pilot

CPU-only pilot, units m = omega = hbar = 1. This is a standalone toy numerical benchmark, not an integration with Strategy IX or a complexity claim.

## Reproduce
Python 3.10+ with NumPy and SciPy. The archived run used Python 3.13, NumPy 2.3.5, SciPy 1.17.0. On Linux/macOS:

```sh
python -m pip install numpy scipy
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python run.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python audit.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python qmc_check.py
sha256sum -c SHA256SUMS # run against the original archived files before rerunning; timings vary
```

`run.py` executes six cases at t = 0, 0.5, 1, 2, 4. For one mode, H = (p^2+x^2)/2 + lambda*x^4/4, with lambda = 0, .05, .2, .8. For two modes, H = sum((p_i^2+x_i^2)/2) + .65*x1*x2 + lambda*x1^2*x2^2/2, lambda = 0 or .2. The initial wavefunction is a displaced product of oscillator vacua; Wigner covariance is I/2. Means (x,p) are (1.5,.5) or (1,-.5,.3,0) in the order (x1,x2,p1,p2). Quantum reference uses second-order split-step FFT on [-9,9)^d (384/512 or 96^2/128^2 grids, dt .01/.005). The classical model is velocity Verlet applied to the same initial positive Wigner law (Gauss-Hermite in one mode, scrambled Sobol in two modes). Both methods split the same kinetic and potential terms.

Observables: x/2, p/2, x^2/4, p^2/4, p^3/8 for each mode, x1*x2/4 for two modes, and four Weyl characteristic-function values exp(i(k*x+l*p)) per case. The one-mode wavevectors are (k,l)=(1,0),(0,1),(1,1),(2,2); see code for two modes. Max gap is the largest absolute difference over this fixed finite panel, not a probability or a state-distance metric. Wigner negative mass is integral max(0,-W) for one mode. Two-mode pure-state Renyi-2 entanglement is -ln Tr(rho1^2). No full two-mode Wigner-negativity calculation is attempted.

`audit.py` compares the two quadratic models with an independent analytic symplectic Gaussian solution. It also refines the strong quartic case (768 grid, dt=.0025, 192/256 Gauss-Hermite points per axis). The latter quadrature still has a late-time convergence issue. `qmc_check.py` cross-checks that case with independent scrambled Sobol sets of 131072 and 262144 trajectories; the latter is used for the strong-case headline value. The separate resolution differences are empirical indicators, not formal bounds or confidence intervals.

## Receipts
- `receipts/results.json`: numerical controls, all checkpoints, per-case timings and environment.
- `receipts/summary.csv`: 30 case-time summaries; strong-case rows are the initial quadrature pilot, superseded by `qmc_check.json` for refined gap estimates.
- `receipts/observables.csv`: 330 individual observable comparisons (the initial pilot).
- `receipts/audit.json`: analytic Gaussian and high-order quadrature checks.
- `receipts/qmc_check.json`: independent sampling refinement, recommended strong-case estimates.

All seven initial gates and two analytic oracle gates passed. The isolated potential kick gives quantum-minus-classical d<p^3>/dt = .45, matching the analytic Moyal correction (3/2)*lambda*<x>. The strong case has negative mass ~.43465 at t=4 and max finite-panel gap ~.22529 using the finest QMC arm. The quadratic coupled case has nonzero entanglement (Renyi-2 ~.16887 nats at t=4), with close classical phase-space agreement. Initial pilot ~4.5 s, analytic and GH audit ~11.7 s, QMC audit ~1.8 s. Peak RSS per run < 180 MiB (Linux ru_maxrss); measured, not enforced. No GPU or QPU. Timings are not scaling evidence. No formal Lean certificate, no frozen holdout, no efficiency claim, no proof of classical hardness.

## References
- A. Polkovnikov, Phase space representation of quantum dynamics, https://arxiv.org/abs/0905.3384
- E. Bonet-Luz and C. Tronci, Hamiltonian approach to Ehrenfest expectation values and Gaussian quantum states, https://pmc.ncbi.nlm.nih.gov/articles/PMC4893175/
