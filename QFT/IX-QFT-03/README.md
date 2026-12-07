# IX-QFT-03: Locality-restricted leading Moyal corrections

Standalone CPU-only pilot extending IX-QFT-02. No GPU, QPU, repository push, Lean theorem, many-body exact quantum comparison, or complexity claim. All settings chosen by the assistant; main grid specified before executing it, stress grid chosen after observing the pilot. No sealed holdout. See `receipts/summary.json` and CSVs for the headline results; original per-scramble estimates and timing receipts remain archived.

## Reproduction
Python with NumPy, SciPy and Numba; no other dependencies. Commands from this directory:

```
sha256sum -c SHA256SUMS
python gym.py 2 4 8 16
python gym.py 32 64
python reference.py 2
python reference.py 4
python refine.py 4 18 .05 .15
python refine.py 4 18 .2 .4
python refine.py 4 18 0 .4
python audit.py
python refine.py 2 48 .2 .4
python refine.py 2 64 .2 .4
python stress.py
python refine.py 4 22 .05 .15
python summarize.py
```

Receipts may be overwritten when rerunning; timings depend on machine and JIT cache. `reference.py` uses exact finite-dimensional Hamiltonian matrix exponentiation via SciPy `expm_multiply`, with Fock basis convergence checked empirically. It is not exact in the infinite-dimensional Hilbert space. `refine.py` appends cutoff studies, retaining prior cutoffs. No tensor-network reference was completed. Largest Fock-space calculation is 22^4=234256 dimensions. Peak observed process RSS 788540 KiB (about 770 MiB) in this calculation. Main trajectory JIT warmup (first successful run) 4.65 s; cached warmup .224 s. The initial pilot encountered a JSON serialization error (NumPy bool), corrected before the successful archived runs.

## Model and implementation
Open chain, units hbar=m=omega=1, H=sum_i[(p_i^2+x_i^2)/2+lambda*x_i^4/4]+J*sum_i x_i*x_{i+1}. Initial product coherent state with independent positive Gaussian Wigner coordinates, variance 1/2, means x_i=.2+1.3 exp(-(i-j)^2/2), p_i=.1+.4 exp(-(i-j)^2/2), j=floor(N/2). Seven local Weyl observables: x/2,p/2,x^2/4,p^2/4,p^3/8,cos(x),sin(x). The panel's moments are unbounded; these error units are absolute observable differences, not probabilities or state distances.

Sample initial coordinates and insertion time s=t*u using independently scrambled Sobol nets, propagate to s with velocity Verlet and propagate to t using a separate step partition. For each insertion i, reuse the base classical path from s to t, evolve first/second/third momentum-directional derivatives by analytically differentiating the discrete Verlet map, and evaluate derivative of the final observable. The leading term is (lambda*t/4)*E[x_i(s) * D^3_{p_i(s)} (A_j o Phi_{t-s})]. The factor hbar^2 is 1. The full estimate is classical sample mean plus all insertion terms. Only one Moyal insertion is included, so missing higher orders can be large. Third derivative finite difference checks are on the discrete map (6 cases, maximum 5.08e-8); J=0 offsite correction and lambda=0 correction vanish. Harmonic analytic Gaussian control errors <=3.32e-4 on the refined small panels. No validated deterministic error bound.

Insertion truncation keeps full dynamics but sums only |i-j|<=R. Window truncation retains R+2 sites on either side, clipped at physical boundaries, with open edges and the same initial samples cropped. This captures both insertion and boundary errors. Common random numbers make paired truncation errors precise even when the absolute correction estimate is noisy. Main grid N=2,4,8,16,32,64, parameter pairs (.05,.15),(.2,.4), t=2,4, seeds 101/202/303, 1024 samples for N<=4 and 256 otherwise, dt<=.05, R=0..4. Refinement N=64 at t=4: 1024 samples, four new scrambles, dt<=.025, R=1..4. Small-chain quantum comparison: average of four 8192-sample scrambles with dt<=.025. The table's `reference_resolved` simply marks observed cutoff difference <.001, a retrospective descriptive threshold, not a rigorous convergence certificate. The strong four-mode reference fails this check (d14->18 gap .0108/.0330). Strong two-mode reference refined to d64, d48->64 gap <=7.94e-5. Weak four-mode refined to d22, d18->22 gap <=2.21e-4. No separate time-step vs QMC convergence decomposition was done for the small nonlinear cases.

## Results and limitations
- At N=64, lambda=.2, J=.4, t=4, independently refined R=2: worst paired window difference .0006692, omitted-insertion difference .00007735. R=4: total difference 2.563e-6. These are empirical errors against the leading-order full estimator, not against quantum evolution. At the same strong setting the maximum across-observable correction standard deviation across four scrambles is .01443, much larger than the spatial truncation error.
- Timing audit measures actual separate runs from sample generation through reduction, excluding startup/JIT compilation; same 512 draws, dt<=.05, lambda=.2, J=.4, t=4, three seeds. Fixed R=2 and two-site halo uses nine oscillators for N>=16. Median full/local at 64: .5163/.01872 s, 27.59x relative to this full all-site correction implementation. Different draws are used for these timing arms (each arm samples its own dimension); paired accuracy is measured separately using common samples. There is no comparison with optimized full correction implementations, tensor networks, or an exact quantum solver at large N. Timing excludes imports, process startup and JIT; kernel cost benefit is measured, not end-to-end startup amortization. Fixed-radius scaling does not imply uniform accuracy as t grows.
- Long-time stress uses six unsealed parameter/time pairs, 3 independent scrambles, N=64, 512 samples, dt<=.05, R=0..6. At lambda=.2,J=.4,t=8, R=2 paired error .02071, R=4 .0005357, R=6 .00003413, while absolute correction scramble SD is .20755. In the stress group, radius two also exceeds .001 at some t=4 cases. Couplings were confounded in the initial grid and partly separated in stress. No statistical independence claim across observables/radii.
- Small quantum checks: weak two-mode t=4 .01260 -> .0003201, strong two-mode .05555 -> .004416, weak four-mode .01176 -> .0005188. Strong four-mode unresolved cutoff; its apparent improvement cannot be relied on quantitatively. Analytic harmonic and decoupled controls pass. No extrapolation of small-chain quantum accuracy to 64 modes.
- 360 main radius panels, 32 refinement panels, 126 stress panels, total 518 paired radius panels (3626 observable comparisons). The archived summaries are generated by `summarize.py`; this also checks shapes, finiteness, and analytic derivative/zero controls. Future work: independently calibrate a radius selector and correction variance/remainder monitor, then compare to a tensor-network quantum reference with a matched observable tolerance. A Lieb-Robinson style derivative-tail bound for this unbounded quartic model would need its own proof and initial-state tail handling.

Background: Polkovnikov, arXiv:0905.3384; Raz and Sims, arXiv:0902.0025; Nachtergaele et al., arXiv:0712.3820. These works motivate locality and response methods; no theorem from them is asserted to certify the third-order derivative truncation here.
