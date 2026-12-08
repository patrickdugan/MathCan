# IX-QFT-27: shared-suffix third-order derivative sweep

Parent `440c7c6ee0979805b205d104ca25d01e38c397ec` (PR 357). Frozen protocol `fb9e9208274ec8e71ce45c17f38ba002f6d875cb`. CPU-only. **Kernel PASS; estimator FAIL (0/4 cells).** The packed sweep is useful as an exact derivative kernel for the discrete local map, but the tested all-node estimator is not promoted over w7r2.

## Kernel

Pull back the two terminal coordinates through sparse elementary shears, exploiting symmetry of the third derivative. Merge adjacent half kicks at fixed position. Momentum-direction derivatives can be extracted at the intermediate node since a kick translates momentum at fixed position. Recover seven scalar responses by the univariate chain rule. Dense cubic tensor storage is 43,904 bytes; packed is 8,960 bytes (79.6% reduction of the cubic tensors alone). Both use 3,360 bytes for gradients/Hessians; packed additionally uses a 21,952-byte lookup table. Trajectory storage and other work arrays are excluded from these figures.

| Workload | Dense vs forward64 | Packed vs forward64 | Packed vs forward8 |
|---|---:|---:|---:|
|257 reference|2.086|3.226|0.888|
|257 stress|2.258|3.483|0.841|
|513 reference|1.792|2.368|0.933|
|513 stress|1.971|2.679|0.935|

Ratios are median charged time of the named forward baseline divided by charged sweep time, including full trajectory and apportioned draw cost. Both sweeps passed all numerical comparisons; packed chosen by the frozen rule. On 128 fresh trajectories, 1,097,728 derivative/response entries were checked, with maximum packed response discrepancy 1.933e-12 and maximum packed coordinate discrepancy 3.642e-13. Tolerance: 1e-9 + 1e-10*abs(reference). Agreement is with discrete forward recursion, not a continuous-flow or quantum oracle.

## Estimator

Worst charged efficiency across the two independent cohorts (baseline variance-time product / exact variance-time product; higher is better):

| Workload | Full single | Full block | w7r2 | P4 | P8 |
|---|---:|---:|---:|---:|---:|
|257 reference|7.092|16.989|0.657|0.557|1.402|
|257 stress|0.267|0.539|0.109|0.137|0.160|
|513 reference|2.901|7.649|0.426|0.824|0.440|
|513 stress|5.261|0.873|0.420|1.958|0.280|

Pooled efficiency versus standard w7r2, with descriptive stratified panel-bootstrap 95% intervals: 0.844 [0.521,1.423]; 0.124 [0.046,1.058]; 0.634 [0.337,1.155]; 0.834 [0.465,1.582] in table order. All four pooled point estimates are below 1. Every local-arm/cohort maximum marginal variance corresponds to p^3/8. Largest absolute exact local response in 257 stress is 1019.111 (standard 670.495). This is a diagnostic of remaining phase-space tails, not a proof of their cause.

Timing-only calibration selected 32 exact roots in all cells against 128 standard roots. P4 used 64; P8 used 32/32/64/64. Exact cohort counts were 61/64/64/64. Only 20/24 charged cost comparisons against the three required controls were within [0.8,1.25]; 257 stress standard ratios were 0.777/0.737, and the second 513 stress cohort single/block ratios were 1.372/1.348. No post-test reallocation. All estimator gates failed. Four concurrently pinned workers experienced unequal shared resource contention; Stage A draw cost was apportioned from four-root panels and does not represent the per-root draw cost of larger operational panels. Verification/packaging overlapped the last worker. Timing findings are conditional on this CPU environment. No asymptotic quantum simulation or total quantum error claim.

## Reproduction and tests

Python 3.13.5; NumPy 2.3.5; SciPy 1.17.0; Numba 0.65.1. Pinned inherited inputs are checked in sweep.py. Original full run wall 514.713 s, common JIT warmup 6.418 s; 2,536 test panels, 5,498 distinct component seeds, 161,612 unique evaluated roots. Peak per-worker RSS 274,824 KiB (A), 417,572 KiB (B), including interpreter/JIT and other buffers. Local `python verify.py --direct` passed 57,337 checks with zero direct-regeneration discrepancy. Exact ledger `python compact.py replay --raw` reproduced 220 endpoint comparisons exactly. Remote transfer ledgers round charged kernel/test timings to 10 microseconds and endpoints to float32, retaining binary64 calibration. `python compact.py replay --raw --transfer` reproduced 220 comparisons, max relative discrepancy 1.863e-6, same allocations and gates. Full seed-only regeneration has not been run. `python compact.py replay --transfer` is the remote seed-based replay command; `--only-a` restricts to the kernel. `python run.py` reruns with fresh timings. The standalone archive contains all eight raw compressed receipts, exact and transfer ledgers, direct verification outputs, inherited dependency sources and a SHA-256 manifest. The remote tree contains code, frozen protocol, verification summary, raw SHA-256 manifest and compact transfer ledgers; direct git push from the execution container failed at DNS, so the compact files were committed using the GitHub connector. The raw archive is supplied separately.

## IX-QFT-28 proposal (not executed)

Isolate the residual phase-space variance of the exact conditional mean. Use independent pilot roots to test dependence of the squared cubic response on central initial quadratures. Freeze a dyadic stratum proposal with a defensive uniform component and exact probability-mass weights on the discrete Sobol grid; preserve support, keep the independent full-minus-local residual unbiased, and charge proposal fitting and sampling. Compare exact and P4 weighted estimators against ordinary w7r2 at matched costs with fresh cohorts. First profile draw/path/sweep separately and test amortized draw initialization and precomputed packed shear indices; report root counts and weight tails. Require fresh efficacy and cost matching before promoting any estimator. No claim from IX-QFT-27 that a weighted method will succeed.
