# IX-QFT-24: Large-chain confirmation

**Decision: both primary confirmation gates fail.** All six preregistered CPU workloads completed. The seven-mode, two-residual estimator passes the cell-level gate at 513 modes in both regimes, but fails at 257 modes. Neither frozen candidate earns cross-size advancement.

Parent IX-QFT-23: `baa0559f72a4aafa2f1740bff739de6aa89dc446` (PR 351). Protocol committed at `720ba08ad75f978f42f8283fd239a70436bb0df9`. Reference regime (lambda,J,t)=(.15,.4,8); stress (.20,.48,12). Inherit the finite-step radius-two leading Moyal response, dt=1/64, 128 aligned mirror nodes, seven observables. Candidate local count 128, residual count 2 or control 8. Two fresh independent cohorts of 64 candidate panels, timing-matched full baselines with 64..128 panels per cohort. w7r2/w7r8 share a local panel and each pays its full time. Width-nine panels and baseline panels use independent scrambles. Calibration charged. No clipping.

## Charged efficiency

Worst variance-of-cohort-mean times charged runtime efficiency over two fresh cohorts and two full-mirror references (baseline/candidate, larger is better).

| Modes | Regime | w7r2 | w7r8 | w9r2 | Cell passes |
|---:|---|---:|---:|---:|---|
|129|reference|3.884|3.430|4.478|w7r2,w7r8|
|129|stress|1.603|1.369|1.544|none|
|257|reference|1.043|.921|.854|none|
|257|stress|.518|.450|1.524|none|
|513|reference|9.925|8.514|7.421|w7r2,w7r8|
|513|stress|2.738|2.365|2.893|w7r2,w7r8|

All 72 full-mirror charged cost ratios pass the [.8,1.25] band (actual .85728..1.17005). Gate requires every cohort >=2x versus both full mirrors, >=1x versus fixed w7r8 (except control itself), and lower pooled descriptive bootstrap endpoint >1 versus every relevant comparator. 257 reference w7r2 pooled single 5.565 [1.524,15.536], block 2.251 [1.280,4.249], but one cohort block efficiency 1.043. 257 stress w9r2 pooled single 5.237 [1.131,17.397], block 9.940 [.762,39.501], w7r8 1.617 [.225,5.754]. These fail their respective cross-size confirmation conjunctions.

513 reference w7r2 pooled single 13.923 [4.233,31.140], block 22.666 [4.503,59.118], w7r8 1.163 [1.155,1.172]. 513 stress w7r2 pooled single 4.401 [1.275,15.550], block 5.772 [1.290,22.688], w7r8 1.146 [1.108,1.161]. w9r2 at 513 stress: single 5.469 [1.764,13.623], block 7.173 [1.927,20.014], w7r8 1.424 [.454,3.696]. At both 513 cells w9r2 misses the control comparison. Bootstrap: 4000 panel-level draws, stratified by cohort, shared indices for the shared G7 panels, independent between widths and baselines; intervals descriptive, not simultaneous bounds.

## Paired local-response diagnostic

16 fresh independent 128-root panels per workload; width 7/9 computed on the same full trajectory. Full derivatives on the first 32 roots per panel (512 matched full roots). The prefix agrees exactly with the inherited 32-root evaluator in the direct checks. The increment fraction is Var_trace(panel mean G9-G7)/Var_trace(panel mean G7); the next column is Var_trace(G9)/Var_trace(G7). The residual fractions use pooled matched root variances, not panel variance estimates.

| Modes/regime | Increment fraction | G9/G7 panel trace | Residual/full w7 | w9 |
|---|---:|---:|---:|---:|
|129 ref|6.496e-7|1.000119|4.647e-6|2.239e-9|
|129 stress|4.486e-4|1.005712|1.140e-4|2.788e-6|
|257 ref|4.696e-6|1.001710|3.293e-6|1.427e-9|
|257 stress|7.050e-4|1.005176|1.878e-4|7.411e-7|
|513 ref|1.536e-6|.999626|2.781e-6|1.096e-9|
|513 stress|1.520e-4|1.010432|8.864e-5|1.252e-6|

The width-nine increment is <0.071% of width-seven panel trace variance; the width-nine local panel trace differs by at most 1.05%. A post-hoc audit of the actual fresh test panels finds residual/local panel trace variance ratio at most .003154 (0.3154%) across all 18 cell/arm combinations. This ratio is descriptive; finite-sample covariance is not assumed zero. Largest test residual is 11.7489 (w7r8 at 257 stress), with no clipping. Every one of 60 arm/cohort max marginal variance indices corresponds to p^3/8. In the 257 stress block-mirror arm, the largest single panel contributes 85.73% of the pooled centered sum of squares of that observable (descriptive, computed after testing). High efficiency ratios can therefore reflect a few extreme baseline draws. Full derivative time at 513 reference was 2.364 s for 512 audit roots; full trajectory time 2.129 s for 2048 audit roots; G7/G9 jet times .476/.551 s for 2048 roots. At 513 stress corresponding times 3.583, 3.100, .735, .846 s. Local responses still propagate the full classical trajectory. No physical oracle, total quantum-error bound or asymptotic advantage is claimed.

## Replay and verification

249.5945 s parallel wall time including 5.1704 s warmup; cases pinned to distinct cores with changing concurrent load. 4474 logical test panels; 8446 distinct audit/calibration/test component seeds; 265296 unique root evaluations counting shared roots once. Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1. No GPU/QPU. Applicable AGENTS.md paths checked and absent.

From QFT/IX-QFT-24, `python run.py` produces new timing-dependent receipts. `python verify.py --direct` passed 66637 checks including recomputed statistics, distinct seed schedule, allocation replay, direct numerical comparisons (maximum discrepancy 0). `python compact.py replay --raw receipts/run.json.gz` passed all 372 endpoint comparisons; max relative difference 1.241e-5 from 10-microsecond timing and float32 endpoint quantization. Six compact ledgers preserve original binary64 calibration timings, exact baseline counts, rounded panel timings and expected endpoints. Full seed-only regeneration has not been executed. Raw gzip SHA-256: `b705323621c6f3a78a5c57005f2908aa08d17495ee4d851e411d1f421c54626e`. Full raw vectors in standalone archive, not in Git because direct Git transport is blocked at DNS (github.com). The archive includes pinned parent evaluator source and supported exact IX-QFT-19 evaluate prefix, full IX-QFT-06 gym, scripts, raw receipt, logs, compact ledgers, verification and post-hoc summary. Source and ledgers hash-verified against the repository. Hosted CI status reported separately.

## Proposed IX-QFT-25 (post-hoc)

Focus on p^3/8 response variance while keeping the seven-observable target. Compare protected w7r2 with equal-cost local-panel antithetic Gaussian reflections about the specified means and a stratified local Sobol design (prespecified central phase-space and insertion-node strata, exact probability weights). Independently test a cheap analytic or fitted control variate only with known expectation or independent unbiased correction; charge fitting and extra path work. Freeze design before fresh tests, compare against both full mirrors, retain the w7r2 control, preserve raw tails, and report both max marginal and trace variance. Use 257/513 reference/stress as primary cells and independent pilots to assess which coordinates actually drive large cubic responses. No candidate selection or IX-QFT-25 result is asserted here.
