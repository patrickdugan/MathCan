# IX-QFT-11: Gaussian coordinate transport

CPU-only continuation of IX-QFT-10. Pinned base: `2da357398b7d8d5a4a7b84fc2cd084d15ed5d5c9`. See `PROTOCOL.md` and `frozen.sha256` for the design fixed before running evaluated panels. Target is the seven radius-two leading Moyal correction observables under full-chain finite-step velocity-Verlet dynamics; no new quantum reference, spatial-tail or perturbative-remainder certificate.

## Construction

A standard d-dimensional Gaussian equals an independent chi-square(d) square-root radius times a uniform spherical direction. Generate the direction by normalizing d independent standard Gaussians and the radius with a separate inverse-CDF coordinate. Keep exterior Gaussian coordinates and time independent under the uniform integration law. The numerical transformation clips inverse-CDF inputs to [1e-15,1-1e-15]. Under randomized Sobol sampling it changes the integrand, and the finite-panel correlation structure; no general variance reduction follows. Central-site, three-site, five-site and all-site transforms use d=2,6,10,2N respectively. Padded Cartesian uses the same Sobol dimension/order as radial arms but ignores the extra radius coordinate. Original Cartesian uses inherited draw. All arms target the same finite-step expectation, up to floating point and clipping effects. No path is clipped or removed on the basis of its response.

## Observed efficiency

Primary metric: worst marginal between-scramble variance times total measured panel runtime (sampling, solver and diagnostics included, common warmup excluded). Report baseline/candidate ratios. Two independent 20-scramble cohorts, 512 paths each. Fixed path budget and measured cost adjustment, not literal equal wall-clock budget or an established cost-scaling law. Ref gap metrics are secondary and reference uncertainty remains. A/B ratios against original Cartesian:

| N, lambda, t | Padded | Radial 1 | Radial 3 | Radial 5 | Radial all |
|---|---:|---:|---:|---:|---:|
| 9,.20,4 | .838/.861 | .846/.966 | .828/1.089 | .547/.578 | .370/1.252 |
| 13,.20,8 | 1.302/.861 | .765/1.010 | .455/.720 | .543/.742 | .841/1.288 |
| 13,.15,4 | 1.084/.597 | .846/.655 | .807/.626 | .543/.601 | .635/.526 |
| 17,.15,8 | 1.434/1.112 | 2.234/.450 | 1.186/1.607 | 1.018/.703 | 1.931/1.140 |

All four radial candidates fail the frozen primary gate. The stronger late-time reference has substantial between-scramble variability despite 32768 paths. Whole-chain radial transport improves on both baselines on both larger late-time transfer cohorts, but one padded-relative improvement is only 1.025x. No stable twofold primary improvement. The five-site radial reparameterization's exploratory IX-QFT-10 improvement does not replicate. Median runtime on the tested workloads is about 33, 76, 39 and 92 ms per arm respectively. Times are machine-specific and are not confidence bounds.

## Reference and rare-response diagnostics

Each case has 8 separately seeded Cartesian scrambles of 4096 paths (32768 total). Maximum between-scramble SE across observables: .0018613, .0282527, .00085765, .0151329. Across all arms/cohorts, max observed discrepancy from independent reference normalized by combined empirical SE = 2.5983 (descriptive, not a simultaneous confidence interval). Reference is finite-step leading correction, not the exact quantum target.

Maximum absolute response mass in top ceil(1%*M) paths, across reference panels vs test panels: 28.74%/43.10%, 43.55%/66.62%, 22.21%/38.15%, 39.73%/63.94%. The strong late-time test has a maximum individual absolute response of 367.25. These are observed concentration statistics, not a proof of heavy-tail asymptotics. The test's top 6 paths and reference's top 41 paths are slightly different fractions of their panel sizes. No clipping of responses, fitted policy, or variance guarantee. A high-sample reference cannot establish the accuracy of the Moyal truncation.

## Reproduction and audit

From MathCan/QFT with IX-QFT-06 present: `python IX-QFT-11/experiment.py`, then `python IX-QFT-11/verify.py`. Requires NumPy, SciPy and Numba. The archived `receipts/run.json.gz` is the original raw JSON, gzip with mtime=0; verify.py reads raw or compressed. `cd IX-QFT-11 && sha256sum -c SHA256SUMS` verifies archived bytes before replay. Fresh runs overwrite raw receipts and machine-dependent timing. Verify script checks inherited Git blob hashes, frozen protocol/source, all 992 distinct seeds, finite panels, budget and diagnostic invariants, summaries, and independent sampler moments and harmonic zeros. 7965 checks pass. Maximum sampler mean error .000684; covariance error .022437; radial CDF reconstruction error 2.22e-15; harmonic correction exactly zero. These sampler checks are empirical (except verifying reconstructed numerical radial CDF), not rigorous discrepancy bounds. 960 test panels + 32 reference panels = 622592 path evaluations (excluding warmup and audit). Main run 79.964 s including 6.305 s warmup; peak main RSS 320276 KiB. Zero GPU/QPU. No Lean proof or continuum/quantum-error certificate.

## Next direction

The reference noise and concentration diagnostics motivate conditional integration of insertion time for each initial Gaussian point. Compare independent joint-time Sobol against conditional deterministic quadrature of the time integral, at matched charged costs; keep all rare responses. Test multiple time-node counts, nested quadrature bias against refined conditional references, and independent high-sample scrambles. The underlying finite-step map changes its step count with insertion time, so avoid asserting high-order smooth quadrature convergence without measurement. Separate conditional integration bias from sampling variance; no clipping or unaccounted reference/fit costs. Preserve the negative coordinate-transport result.

Raw uncompressed receipt SHA-256: `c1f54b915f4a87c8695becc88b8e27f35cbbd7e300a8ca28385f32ab95807d0e`.
