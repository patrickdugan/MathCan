# IX-QFT-10: Radial-stratified phase-space sampling

CPU-only development pilot following IX-QFT-09. Target: radius-two leading Moyal correction under full finite-chain finite-step classical dynamics, same seven observables and initial Gaussian as IX-QFT-06. This study does not address the quantum remainder, spatial truncation, or continuum error. See PROTOCOL.md for the frozen workload, arms and advancement rule (documented during execution; not a sealed external preregistration).

## Sampling construction

For the five central insertion sites, let z be their ten centered standardized coordinates (each coordinate has unit variance after multiplication by sqrt(2)). The squared radius r^2 has chi-square(10) law, independent of the direction z/||z|| and of the exterior Gaussian coordinates. Sample a uniform variate in a fixed CDF interval, invert the chi-square CDF, and multiply an independent normalized ten-dimensional Gaussian direction by the resulting radius. Keep exterior normals and time independent in the underlying uniform integration law. The mixture with the known CDF interval masses recovers the original law. This radius is a proxy for energy, not the physical coupled quartic Hamiltonian energy. Numerical clipping in the inverse CDF at 1e-15 and 1-1e-15 makes this a floating-point approximation. Randomized Sobol sampling changes the correlation structure between paths; no general RQMC rate follows from the construction.

Four radial CDF intervals with masses 1/2, 3/8, 3/32 and 1/32 receive equal counts. The crossed design uses eight equal time strata times four radial strata. Each cell has 16 paths and exact product mass. The original joint Sobol arm and equal time-only arm are controls. The unstratified radial parameterization isolates the coordinate change from the effect of stratification. All arms have exactly 512 trajectories, with separate seeds across arms and strata. No fit. Charge full sampling and solver times; common JIT warmup excluded.

## Results

Metric is the square of the ratio of the largest across-observable between-scramble SD times the ratio of total measured panel time (baseline/candidate). Larger than one indicates better observed efficiency. Two independent 12-scramble cohorts per case. Values below are A/B against original joint-time Sobol.

| N, lambda, t | Time only | Radial parameterization only | Radial strata | Crossed strata |
|---|---:|---:|---:|---:|
| 9,.20,4 | .596/2.850 | 1.200/2.432 | .837/1.337 | .299/.455 |
| 13,.20,8 | .096/3.725 | .191/4.533 | 1.091/2.716 | .185/.781 |
| 13,.15,4 | 1.039/.724 | 1.596/1.180 | .665/.913 | .532/.985 |
| 17,.15,8 | 1.351/.723 | 2.986/1.017 | 1.394/1.004 | .746/2.521 |

The primary gate (crossed strata >=2x versus both joint and time-only on both primary workloads in both cohorts) fails. Crossed strata lose to joint in all four primary cohorts, with median runtime 75--77 ms versus 35 ms at t=4, and 136--138 ms versus 88--89 ms at t=8. Radial strata improve the strong long-time case against joint in both cohorts, but one gain is only 1.09x. The unstratified radial coordinate change improves both cohorts in three workloads, but its remaining workload varies from .19x to 4.53x. Secondary observations are exploratory. A small number of heavy-tailed paths can dominate a cohort; the largest absolute path response in the t=8 strong-coupling time-only arm was 577.56 in cohort A. No stable general twofold gain. No certified variance or bias bounds and no new quantum or tensor-network references. Different seeds across arms, rather than matched common random numbers. Workload, quantile cuts and allocation are chosen development parameters. The cell count and inverse-CDF overhead are charged; no policy fitting. Zero GPU/QPU.

## Reproduction

From MathCan/QFT with IX-QFT-06 present, run `python IX-QFT-10/experiment.py`, then `python IX-QFT-10/verify.py`. NumPy, SciPy and Numba are required; the inherited kernels match the pinned base commit. The archived `receipts/run.json.gz` is the original raw JSON compressed with gzip (mtime=0); `verify.py` accepts raw or compressed JSON. A fresh run writes `run.json`, with machine-dependent timing and corresponding metrics. Original raw SHA-256 is `712f1bff4c770aa922298267a45255402c9452c71c7e5e6abd0441fff6fdb9b0`. Use `sha256sum -c SHA256SUMS` before replay.

480 arm panels, 4,416 unique held-out cell seeds, 245,760 path evaluations (excluding warmup and audit). Primary run elapsed 44.775 s, warmup 5.334 s, peak RSS 286492 KiB. 25,356 audit checks pass, including exact cell weights, weighted receipt replay, source hashes, seeds, independently sampled conditional radius moments and harmonic-zero control. Max conditional radius mean error .0007004; max reconstructed standardized mean error .001121; max second moment error .002528. These are numerical checks on the Gaussian sampler, not formal error bounds for response estimates. See raw receipt, summary and verify.json.

## Next: coordinate transport and rare-response diagnostics

Before additional stratification, compare low-dimensional Gaussian coordinate reparameterizations (central site, 3-site, 5-site and whole chain) with an explicit equal-cost budget. Use a predeclared multi-cohort design and independent large-sample reference for the finite-step leading correction. Audit upper-tail contribution and empirical stability across growing scramble counts. No robust estimation method may silently clip or discard the tail: any clipping requires an explicit bias estimate or bound. Preserve the failed crossed-strata result.
