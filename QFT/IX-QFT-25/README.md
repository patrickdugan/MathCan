# IX-QFT-25: Cubic-response variance reduction

**Decision: all three advancement gates fail, in every cell.** All four preregistered CPU workloads completed. Ordinary w7r2 remains the incumbent. Parent `ec978376fecca96051a1d00de1a2ffcbb09d2f7c` (draft PR 352); protocol commit `4760e978a28d3e4b241aeca5cc66ee697e90c384`.

The inherited target is the radius-two finite-step leading Moyal insertion response, dt=1/64 and 128 aligned mirror nodes, seven observables. Four workloads: n=257/513, reference (.15,.4,8), stress (.20,.48,12). All local arms use 128 G7 evaluations and independent two-root F-G7 residuals; std/CV share roots and each pays the full evaluation cost. Two fresh cohorts of 32 local panels, full mirrors timing-matched with 32..64 panels. Independent pilot of eight 128-root panels selects the stratum coordinate and fits zero-mean polynomial controls; charge the pilot separately to strat and CV. No response clipping.

## Results

Worst charged max-marginal efficiency against ordinary w7r2 over two independent cohorts (incumbent/candidate, greater than one favors candidate):

| Modes/regime | Antithetic | Stratified | Polynomial CV |
|---|---:|---:|---:|
| 257 ref | .955 | .589 | .828 |
| 257 stress | .529 | .118 | .820 |
| 513 ref | .751 | .825 | .833 |
| 513 stress | .107 | .182 | .832 |

Worst against both full mirrors over both cohorts:

| Modes/regime | Antithetic | Stratified | Polynomial CV |
|---|---:|---:|---:|
| 257 ref | 2.019 | 1.246 | 1.495 |
| 257 stress | .493 | .253 | .765 |
| 513 ref | 1.758 | 2.107 | .903 |
| 513 stress | .346 | .586 | 1.849 |

Full-mirror charged cost match [.8,1.25]: anti 16/16 (1.0971..1.1509), CV 16/16 (.9111.. .9682), strat 0/16 (.6021.. .7143). Strat used six independent scrambled subpanels and charged the pilot; draw initialization and path/jet time were not separately instrumented, so the precise source of its extra cost is unresolved. Calibration targets the median candidate cost, not each candidate individually; unmatched results remain descriptive. 257 reference antithetic efficiency vs std was 2.240/0.955. 513 reference stratified uncharged cubic variance ratios were 1.521/6.528, but charged results missed the screen. CV uncharged cubic variance ratios were .998753..1.001690 across all eight cohorts; pilot cost makes the paired charged comparison unfavorable even with almost identical variance. All bootstrap comparisons against std have lower endpoint below one; CV intervals are entirely below one. Bootstrap intervals are descriptive, with independent panels as units and shared indices for std/CV. The strict gate and all negative results are preserved.

## Pilot and tails

| Modes/regime | Chosen coordinate | Pilot max abs cubic | Ordinary max | Antithetic max | Stratified max |
|---|---|---:|---:|---:|---:|
|257 ref|central p|25.151|56.959|51.807|84.972|
|257 stress|x at offset +1|429.445|1157.080|1928.624|2185.546|
|513 ref|central x|19.228|167.601|58.858|31.887|
|513 stress|x at offset +1|565.596|674.017|1643.234|1205.720|

Tail maxima are from raw local cubic responses; sampling designs differ. They are descriptive and do not prove a population tail law. The selected coordinates are conditional-mean pilot scores, not causal attribution. Ordinary and antithetic target the same discrete 30-bit Sobol marginal; antithetic complements Gaussian-coordinate integers, giving exact grid preservation (a near Gaussian reflection, rather than exact reflection of the floating-point Gaussian values). Strat weights are the integer root proportions 16/32/16 in each of two equal-mass folded-time quarters. Folding is valid because the inherited paired nodes swap under time reflection. Polynomial features have known zero means in exact arithmetic on the finite uniform grid, with the second moment (1-B^-2)/3; actual binary64 arithmetic rounds that moment. Fit is independent of tests. These are finite-grid expectation identities under the randomized-uniform marginal model, subject to numerical rounding. The verifier checks the inherited ordinary evaluator and mirror symmetry, with max direct numerical discrepancy 2.842170943040401e-14. No physical oracle, quantum-error certificate or asymptotic advantage is claimed.

## Reproducibility

CPU wall time 114.412189 s including 5.282606 s common warmup; four cases concurrently on distinct pinned cores, changing shared hardware load may affect timing. 1778 logical test panels, 4130 distinct pilot/calibration/test component seeds, 120544 root evaluations (shared std/CV counted once, antithetic pair counted as two evaluated roots). No GPU or QPU. Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1. Applicable AGENTS.md paths checked and absent. Local execution uses supported exact IX-QFT-19 evaluate prefix and pinned full IX-QFT-06 gym; full inherited sources available in the repository.

From this directory: `python run.py` for fresh timings; `python verify.py --direct` for archived raw receipt replay. 25,648 checks passed including direct regeneration of first test components, pilot fit, CV arithmetic for every paired test panel, allocations, seed schedule, bootstrap and gate arithmetic. `python compact.py replay --raw receipts/run.json.gz` passed 360 archived endpoint comparisons; max relative error 1.52714e-5 from 10-microsecond time and float32 endpoint encoding. `python compact.py replay` regenerates from seeds; full seed-only regeneration has not been executed. Timing-dependent allocations on fresh runs can vary. Raw receipt SHA-256 `cb260cf49bd1b05134047bf764a2ef7af9e53f7cfe521b0ee02e02c775fef781`. Four compact ledgers retain exact calibration/pilot timing, original allocation counts, quantized panel costs and expected endpoints, not every raw vector. Full raw archive provided separately; direct git transport failed at DNS (`Could not resolve host: github.com`). Source and ledger Git blob IDs verified remotely. Hosted CI status reported separately.

## Proposed IX-QFT-26: Conditional insertion-node integration

Measure a variance decomposition of G7(X,U) on independently sampled full classical paths: Var(E[G7|X]) and E[Var(G7|X)] using all 64 distinct mirror-node pairs per path for a small diagnostic. Reuse stored paths for local jets. Compare randomized 2/4/8-node-pair conditional averages against the single-pair incumbent, with independent phase-space roots, equal charged runtime and exact uniform node weights; retain matched residual corrections with independent roots and both full mirror controls. Freeze allocations only after independent diagnostics. If the conditional-time term is small, redirect to phase-space tail importance sampling with an exactly evaluable density ratio and protected support. Preserve all raw tails and report worst marginal and cubic variance. No IX-QFT-26 result is claimed here.
