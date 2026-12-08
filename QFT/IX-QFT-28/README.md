# IX-QFT-28: defensive discrete phase-space importance sampling

Parent `54bbb1a6ba972f2ff1bb447101a29dadc8b8e7e7` (PR 360). Preregistered protocol `49d11345004b43ec1aba95a0818837286f75d5b7`. **Both global gates FAIL (0/4 cells each).** All four workloads and both independent cohorts completed. The separate post-hoc engineering diagnostics support a faster LMS sampler and a modestly faster packed sweep. Neither optimization was substituted into the frozen importance-sampling tests.

## Proposal and independent audit

Four quartile strata of one of six initial coordinates have target mass 1/4. Counts c_k >=2 sum to 16; proposal mass c_k/16 and weight 4/c_k. The exact discrete importance identity holds under the independent randomized uniform marginal law; binary64 arithmetic rounds rational weights. There is no clipping or self-normalization. Pilot fits minimize the estimated cubic second moment, not panel variance; 256 fit roots and 128 disjoint audit roots per workload. Weighted and unweighted arms share underlying extra-coordinate scrambles and the independent original-measure two-root full-minus-local residual. Full pilot cost is charged separately to each weighted arm.

| Workload | P4 coordinate/counts | Exact coordinate/counts | P4 audit ratio | Exact audit ratio |
|---|---|---|---:|---:|
|257 ref|1: 2/3/2/9|1: 2/3/2/9|1.481|1.909|
|257 stress|1: 2/2/2/10|4: 2/8/2/4|1.671|0.680|
|513 ref|1: 2/2/3/9|1: 2/2/3/9|1.667|1.641|
|513 stress|1: 2/2/2/10|1: 2/2/2/10|2.493|2.352|

Coordinate 1 is central x. Audit ratios are unweighted/weighted predicted second moments on independent uniform roots, not RQMC panel gains. Seven of eight ratios exceed 1; the weak stress exact fit was retained. Weights are in [.4,2] by construction.

## Fresh charged efficiency

Minimum over the two cohorts; variance of cohort mean times charged runtime (baseline/candidate, larger favors weighted arm).

| Workload | wp4/single | wp4/block | wp4/std | wp4/p4 | wexact/single | wexact/block | wexact/std | wexact/exact |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|257 ref|6.169|28.694|1.087|1.092|3.690|17.162|0.650|1.349|
|257 stress|9.252|29.090|1.048|1.025|16.824|3.385|1.906|0.295|
|513 ref|21.855|32.405|2.301|1.316|13.922|23.179|1.552|0.770|
|513 stress|9.384|68.311|3.488|1.411|11.291|36.212|1.925|0.777|

53/64 charged comparisons met [.8,1.25]. The 513 reference wp4 arm met all eight cost and point thresholds but paired pooled wp4/p4 was 1.317 [0.850,2.033]; lower bound misses one. The 513 stress wp4 arm met all point and bootstrap thresholds: pooled wp4/std 3.537 [1.435,7.666], wp4/p4 1.870 [1.049,3.244], wp4/single 14.600 [5.770,28.006], wp4/block 90.263 [12.644,227.826]. The single and block cost ratios 1.340 and 1.321 in one cohort miss the band. No cost rematching or gate relaxation after observing results. All 56 arm/cohort maximum marginal variances correspond to p^3/8. The 257 stress standard local maximum cubic response was 4739.875; weighted P4 raw/weighted maxima 892.893/357.157; weighted exact 186.699/373.398. Different sampled paths prevent causal claims from maxima alone. Bootstrap intervals are descriptive, not simultaneous confidence bounds or rigorous certificates.

Timing-only allocation selected std 128, P4/wp4 64, exact/wexact 32 local roots throughout. Local cohorts generally 64 panels, except exact/wexact 59 at 257 reference. Full mirrors use 16 single or 12/16 block roots and 32..37 panels. All fits, allocations and counts frozen before fresh tests. Pilot profiling (draw/transform, path, sweep) found draw/transform 7.7..17.5%, path 14.7..23.6%, sweep 60.1..76.9% of measured pilot component time. Four pinned CPU workers ran concurrently; separate post-hoc engineering diagnostics ran on a spare core after some workers finished. Unequal shared resource contention and changing load can affect cost ratios. The diagnostic audit is excluded from operational charges per protocol.

## Post-hoc engineering diagnostics

`profile.py` precomputes cubic shear indices (48,368 bytes of tables), passes all 32 same-trajectory comparisons against the packed parent kernel with zero maximum discrepancy and achieves 1.046..1.138x median derivative-sweep speedup (excludes path/draw). A shift-only diagnostic is faster to initialize but changes the scramble law; it was not used in the frozen benchmark.

`draw_fast.py` caches the original direction numbers and generates independent 30-bit digital shifts and independent unit-diagonal lower-triangular binary matrices, matching the LMS+shift randomization law under the uniform-bit model. It transforms only the first log2(m) direction columns needed for a power-of-two panel. The seed mapping differs from SciPy. Private SciPy direction-number and scramble interfaces are used for setup/checks; version compatibility requires testing. This is a post-hoc microbenchmark, not a fresh estimator variance comparison.

| Modes | 32 roots | 64 roots | 128 roots |
|---|---:|---:|---:|
|257|23.628x|21.532x|20.121x|
|513|23.944x|22.904x|22.120x|

All 484,816 discrete direction-number/point entries agree exactly with corresponding supplied matrix transformations. Ratios are median time of SciPy initialization plus grid generation divided by the partial-column implementation, excluding cached setup, Gaussian inverse CDF, paths and derivatives. These are not end-to-end estimator speedups. Cache bytes 61,920/123,360. Fresh independent-scramble variance and full operational cost remain to be tested.

## Verification and reproduction

Python 3.13.5; NumPy 2.3.5; SciPy 1.17.0; Numba 0.65.1. 3,080 logical fresh test panels, 4,524 distinct component seed IDs (shared paired seeds counted once), 192,364 evaluated phase-space roots (shared residual once, proposal-transformed evaluations separately). Recorded parallel wall 559.209 s including 11.393 s common warmup; final serialization completed at 566.432 s. `python verify.py --direct` passed 59,721 checks, maximum direct discrepancy 2.220446049250313e-16. `python compact.py replay --raw receipts/run.json.gz` passed 352 endpoint comparisons, max relative discrepancy 2.798e-5, identical counts and gates; compact transfer times rounded to 0.1 ms and endpoints float32, calibration original binary64. Full seed-only regeneration untested; use `python compact.py replay` with pinned dependencies. `python run.py` regenerates with new timings. `python profile.py` and `python draw_fast.py` reproduce microbenchmark checks with new timings. The raw archive contains inherited evaluator dependencies, raw receipts, diagnostics, local test outputs, source and SHA-256 manifest. Direct Git transport blocked at DNS; source, four compact ledgers and report pushed via GitHub connector. Hosted checks reported separately. No physical oracle, rigorous quantum error, or asymptotic simulation claim.

## IX-QFT-29 proposal (not executed)

Test the accelerated independent LMS+shift sampler and precomputed packed sweep in an end-to-end, charged, seed-separated comparison. Freeze standard w7r2 and the weighted P4 design with the central-position upper-quartile proposal [2,2,2,10] for a targeted 513 stress confirmation, and retain the 513 reference [2,2,3,9] proposal as a prespecified secondary cell. Compare fast and inherited draws at equal root counts before allocating by time. Use more robust timing-only calibration with repeated randomized-order measurements and disjoint fresh cohorts, charge the proposal's original fitting cost or an explicitly frozen deployment amortization model, and require strict actual cost matching. Include unweighted P4 and both full mirrors. Report separate sampler/path/jet/receipt costs, variance and tails; preserve negative controls. A separate width/phase-space study may follow only after confirmation. No IX-QFT-29 result is asserted.
