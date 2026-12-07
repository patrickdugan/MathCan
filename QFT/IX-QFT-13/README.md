# IX-QFT-13: Unbiased conditional insertion-time controls

CPU-only development pilot stacked on MathCan `c52ab5edab72ff6fd5f98f619de81c2b6d2bb50b` (IX-QFT-12). The target is the radius-two leading Moyal correction of the finite-step velocity-Verlet map with dt=1/64, uniform on 128 fixed midpoint insertion nodes. The target, inherited kernel, seven observables and four workloads are unchanged. This is not a continuous-time or full quantum remainder certificate.

## Estimators

Write f(Z,u) for the correction at fixed Gaussian coordinates Z and discrete insertion node u, and g(Z,u) for piecewise-linear interpolation through k fixed anchors including the first and last nodes. For a uniform U independent of Z in the ideal randomized input distribution,

    E_U[f(Z,U)-g(Z,U)+mean_u g(Z,u) | Z] = mean_u f(Z,u).

The discrete interpolation average is computed exactly as a weighted sum of anchor values (up to floating point). Thus the corrected estimator has no coarse-quadrature bias for this target. The mirror and halfshift pairs are also conditionally unbiased, since u -> 127-u and u -> (u+64)%128 are permutations. This argument is independent of the accuracy of the interpolant. It does not establish absence of floating-point, Gaussian clipping, or fixed-grid modeling error. Each scrambled Sobol point has the required marginal uniform coordinates in the ideal randomized construction; between-point dependence remains and is why efficiency is measured across independent scrambles.

`PROTOCOL.md` and `frozen.sha256` freeze the development design and `run.py`. All arms use identical inherited kernels with a shared classical trajectory per root. The joint sampler uses 512 initial states and one node per state; mirror and halfshift use 256 states and two nodes; CV2 uses 128 states and three nodes (384 charged evaluations); CV3 uses 128 states and four nodes; CV7 uses 64 states and eight nodes. Each workload has two disjoint cohorts of 12 scrambles per arm. Every response evaluation is charged, even when a sampled node equals an anchor. No fitted coefficient or data-dependent selection. All rare responses retained. Time includes sampling, propagation, derivatives, interpolation and diagnostics. Common warmup excluded. The primary metric is baseline/candidate ratio of max marginal between-scramble variance times total panel runtime; trace variance efficiency is also archived. Equal cost is assessed via measured cost adjustment, not exact wall-clock matching.

## Results

All five candidates fail the descriptive advancement criterion: >=2x efficiency on all four primary cohorts and >=1x on all four transfer cohorts.

| Case (N,lambda,J,t) | Mirror A/B | Halfshift A/B | CV2 A/B | CV3 A/B | CV7 A/B |
|---|---:|---:|---:|---:|---:|
| 9,.20,.4,4 | 1.451/1.105 | 1.027/.453 | .717/.303 | .419/.622 | 1.934/.155 |
| 13,.20,.4,8 | 2.178/.987 | .852/2.080 | 1.028/.457 | .175/.258 | 1.129/.381 |
| 13,.15,.4,4 | .947/1.450 | .780/1.698 | .358/.350 | .373/.532 | 1.279/1.073 |
| 17,.15,.4,8 | 6.666/1.171 | 7.225/.531 | 6.345/.957 | 3.192/.678 | .639/.394 |

| Arm | Minimum primary efficiency | Minimum transfer efficiency |
|---|---:|---:|
| Mirror | .987089 | .946830 |
| Halfshift | .453409 | .530642 |
| CV2 | .303191 | .350249 |
| CV3 | .175431 | .373375 |
| CV7 | .155323 | .394079 |

The mirror rule is the strongest worst-cohort candidate. In all eight cohorts its median panel runtime is smaller than joint (roughly 11–14% reduction). It is close to parity at its two weakest cohorts, but fails the gate. The striking gains on the first late-time transfer cohort do not generalize to the second cohort.

### Conditional variance audit

Exact enumeration of all 128 nodes on 16 fresh roots per workload. Ratio of sum over the seven observable conditional variances to the corresponding joint estimator variance (variance conditional on each initial root, averaged over those roots).

| Workload | Mirror | Halfshift | CV2 | CV3 | CV7 |
|---|---:|---:|---:|---:|---:|
| 9,.20,.4,4 | .2814 | .5946 | .7721 | .7569 | .2207 |
| 13,.20,.4,8 | .3635 | .5304 | .9001 | .8660 | .7930 |
| 13,.15,.4,4 | .1967 | .6330 | .8349 | .8156 | .0830 |
| 17,.15,.4,8 | .3622 | .5666 | .9342 | .9195 | .9986 |

Mirror conditional variance reduction is consistent across these small audit sets (63.6–80.3% reduction). This is not the variance of the full estimator: fewer distinct initial roots, residual root-dependent variance, and within-scramble dependence all matter. Dense interpolation can reduce conditional variance while losing end-to-end efficiency. The audit is descriptive and has no confidence guarantee.

## Reproduce and verify

From MathCan/QFT with IX-QFT-06 and IX-QFT-12 present at the pinned parent:

```
cd IX-QFT-13
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python verify.py
# Full development run (overwrites timing receipts; use a separate working copy):
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python run.py
python verify.py
```

NumPy, SciPy, Numba required. The archived completed run took 46.2674 s (0.4283 s common warmup), peak RSS 226760 KiB (~221.4 MiB). Test: 576 arm-panels, 282624 insertion evaluations. Conditional identity audit: 8192 insertion evaluations, 64 independent initial states from four disjoint scrambles. Total test+audit: 290816 insertion evaluations, excluding warmup and verifier fresh controls. The verifier passed 6471 checks, including 580 distinct archived seeds, inherited source Git blob hashes, frozen source hashes, interpolation/permutation identities, archived metric replay, fresh aligned-node checks and all-arm harmonic-zero controls. Maximum conditional-mean discrepancy 1.3322676295501878e-15; max reduction-vs-enumeration gap 1.7763568394002505e-15. GPU/QPU usage zero. The full raw receipt retains every panel aggregate and every enumerated audit node value. It does not retain individual test trajectories; they can be regenerated from the seed schedule.

The first execution was interrupted during the fourth workload; the frozen script was restarted from the original seeds. All reported timings and statistics are from the completed rerun, not a mixture of the two. No externally sealed preregistration. The 12-scramble cohorts and 16-root-per-case enumeration audit are small, especially under heavy-tailed response. No inference of statistical superiority, no new quantum reference, no formal proof, and no hosted CI claim.

## Follow-up: variance-aware antithetic pairing

The mirror permutation is measure preserving and has consistently lower conditional time variance. A general fixed involution pi on the 128 nodes retains the same conditional mean, using one shared trajectory and two response evaluations. Fit a matching of insertion nodes on an independent pilot, using conditional centered response products as pair costs. Compare a frozen matching against mirror and joint on fresh scrambles, charge the entire fitting cost (with declared amortization), evaluate worst-observable variance as well as trace, and test transfer without refitting. No advance until the existing replicated efficiency gate is met. This is a proposed experiment, not a completed result.
