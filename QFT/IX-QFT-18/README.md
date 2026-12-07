# IX-QFT-18: End-to-end variance efficiency

CPU-only development pilot stacked on MathCan `a0d3b860cef6a5884e2521eafde049bbe4879091`. Same seven local observables, five central insertion sites, finite-step velocity-Verlet map (dt=1/64), and 128 aligned midpoint nodes as IX-QFT-17. Target is the expectation of the discrete first Moyal correction over the inherited initial Gaussian. Neither continuous-time convergence nor exact quantum accuracy is claimed.

## Frozen main design

Compare full-chain joint and mirror-paired forward jets with exterior-forced seven/nine-mode complete conditional backward integrals. For each workload, three independent timing-only calibration panels per arm choose the nearest power-of-two root count to a nominal 75 ms, clipped to [8,2048]. Two fresh cohorts of 12 independently scrambled panels each; common seed prefixes within rows, distinct across rows, rotated arm order. Calibration includes no response-dependent decisions. Charge all sampling, full paths, derivative work and reductions, plus the entire calibration cost to each cohort. All samples retained. Common warmup and separately measured diagnostic reference cost excluded from comparative estimator timing.

Independent reference: eight scrambles of 32 initial roots per workload, full-chain forward jets at all 128 nodes. Evaluate matched exterior-forced integrals on these same reference roots. For a candidate, estimate spatial bias from paired root-integral differences. Report its scramble-level empirical SE and maximum observed absolute root error. Three metrics: largest marginal sample variance plus squared paired mean bias (proxy); same replacing absolute bias by |bias|+3 empirical SE (screen); largest marginal average squared difference from the independent reference mean (reference loss). Joint/mirror have zero spatial bias for the finite-grid target. The direct reference loss includes uncertainty of the independent reference; the other proxies depend on finite-sample variance and bias estimates. They are descriptive measures, not rigorous MSE bounds or statistical coverage guarantees. Efficiency is baseline metric times fully charged baseline elapsed divided by candidate metric times candidate elapsed. Because QMC variance and fixed bias do not generally scale as inverse runtime, the adjustment is only a local comparison, and a separate measured cost-ratio gate [2/3,1.5] is enforced. Advancement requires all three metrics >=2 against both baselines in every primary cohort, >=1 in both scaling cohorts, observed bias screen and root error <=.005, and all measured cost ratios within range. See `PROTOCOL.md` and the pre-run `frozen.sha256`.

## Main outcome

**DO_NOT_ADVANCE_END_TO_END.** The strong full-integral runtime result in IX-QFT-17 does not generalize to estimation of the expectation at these sample budgets. The forced arms afford only 8–32 initial roots per panel, versus 64–512 for joint/mirror; complete conditional integration eliminates time-sampling variability but sacrifices many independent initial states. Neither forced arm satisfies the combined efficiency gate. Actual fully charged cost ratios span .492–1.097; some miss the specified matching range. A separate confirmation below addresses that objection.

| N, lambda, t | joint/mirror/force7/force9 roots | force7 vs joint A/B | force7 vs mirror A/B | force9 vs joint A/B | force9 vs mirror A/B |
|---|---:|---:|---:|---:|---:|
|9,.20,4|512/512/32/16|.208/.194|.078/.097|.112/.099|.042/.049|
|13,.20,8|256/256/16/8|.448/.148|.298/.084|1.774/.133|1.281/.075|
|13,.15,4|512/256/32/16|.097/.084|.073/.090|.036/.072|.027/.077|
|17,.15,8|256/128/16/8|.790/.336|.978/.237|.550/.064|.681/.045|
|65,.15,8|128/64/16/8|.418/2.667|.174/1.716|.179/.836|.083/.538|

Each cell is the minimum of the three charged efficiency metrics for that cohort. All J=.4. Worst primary/scaling ratios: force7 .07309/.17364; force9 .02704/.08342. No claim of statistically stable dominance is supported by these finite cohorts.

| N,lambda,t | reference max marginal SE | 7-mode max paired bias screen | 7-mode max root error | 9-mode max paired bias screen | 9-mode max root error |
|---|---:|---:|---:|---:|---:|
|9,.20,4|.0215015|1.036e-7|1.615e-6|1.298e-16|3.997e-15|
|13,.20,8|.156452|1.4804e-4|.01031182|4.975e-6|.000117572|
|13,.15,4|.00954605|8.292e-8|6.596e-7|6.038e-11|4.910e-10|
|17,.15,8|.0793208|.000255639|.004498112|6.306e-6|.000066755|
|65,.15,8|.0450699|.000134874|.003511606|3.525e-6|.000082522|

The 7-mode strong late-time root maximum exceeds the original .005 threshold; the previous smaller IX-QFT-17 samples missed this state. Mean bias screens are small relative to sample variability. The 9-mode approximation passes all observed root-error and bias screens but fails efficiency. The noisy full conditional reference (especially strong late time) limits interpretation of the direct reference loss; the separate variance/bias proxy and screen avoid relying on the reference mean alone.

## Fresh matched-budget confirmation

Post-pilot challenge on the two strong-coupling primary workloads, frozen in `CONFIRM_PROTOCOL.md` and `confirm.sha256` after viewing main results. Use dyadic blocks of one quarter of the main timing-calibrated root counts (minimum 2). Timing-only calibration of three blocks per arm chooses integer block counts to target a 100 ms panel including amortized original and new calibration. Each block is independently scrambled and equally weighted. Two fresh 12-panel cohorts per case, common block seed prefixes across arms but disjoint panel seed sets. Same independent main reference and paired spatial-bias diagnostics; no new reference tuning. All fully charged cost ratios are in [0.8210,1.0498], satisfying the budget match. Neither arm meets efficiency thresholds.

| N,lambda,t | joint/mirror/force7/force9 roots | force7 vs joint A/B | force7 vs mirror A/B | force9 vs joint A/B | force9 vs mirror A/B |
|---|---:|---:|---:|---:|---:|
|9,.20,4|1024/512/32/16|.033/.058|.025/.066|.019/.079|.014/.090|
|13,.20,8|384/192/16/6|1.495/3.999|.454/.788|.562/.884|.195/.174|

A useful late-time result: seven-mode conditional integration beats uniform joint sampling in both matched-budget cohorts, one by about 4x on all three metrics; mirror pairing remains more efficient in both. The nine-mode alternative fails. This supplemental confirmation directly addresses rounding-induced budget mismatch on two cases; it is not a new sealed broad test. Root counts within a scramble are dependent. The confirmation changes QMC design by averaging independent blocks, so it is a separate estimator experiment.

## Verification and reproducibility

From MathCan/QFT with pinned IX-QFT-06/15/16/17 directories:

```sh
cd IX-QFT-18
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify_confirm.py
# Regenerate main and supplemental runs; timings and calibrated counts can differ.
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python run.py
# record successful exit 0 in receipts/exit
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python confirm.py
# record successful exit 0 in receipts/confirm.exit
```

Python, NumPy, SciPy and Numba required. Inherited source Git blob pins checked by run and verifier. Main 4,814 checks; confirmation 3,841; total 8,655 passed. Fresh sparse-node/forward agreement exactly zero, mirror conditional-mean discrepancy <=1.333e-15, same-window backward vs independent forward max error 1.204e-13, harmonic correction exactly zero. Main has 480 test arm panels / 73,152 evaluated roots / 614,400 insertion evaluations, 220 distinct base seeds (including independent calibration/reference), 1,280 reference roots and 163,840 full-chain reference insertion evaluations, plus paired spatial audits of 163,840 insertions per forced arm. Confirmation has 192 arm panels / 864 independent-design block evaluations (shared seed prefixes across arms) / 52,368 roots / 282,624 insertions. Main elapsed 87.93 s including 0.84 s warmup, confirmation 17.70 s including 0.20 s warmup, max RSS 241064 KiB (~235.4 MiB), separate verification. No GPU/QPU. Main launch timed out partway through the second case; interrupted log and completed first-case receipt preserved; full run restarted with the same frozen seed/timing-calibration rule, so chosen counts and timings differ. All headline numbers use completed rerun. Streaming execution unsupported, local subprocess used. Confirmation verifier initially failed writing NumPy boolean to JSON; explicit bool conversion corrected and successful replay passed; failure log retained. Archive preserves receipt bytes, code, protocols and tests. No hosted CI or formal proof claimed by local receipts.

## Next IX-QFT-19: sparse spatial control variates with unbiased correction

The fixed-grid full-chain target can be preserved while exploiting cheaper local calculations: for full and forced responses F(Z,U) and G(Z,U), E[F]=E[G]+E[F-G]. Test a two-level estimator with independently sampled cheap local sparse-forward responses and matched full/local residuals. The exterior-forced forward kernel at a small number of insertion nodes avoids the cost of dense backward tensors. Compare to joint/mirror full-chain baselines, include full path preparation and all residual evaluations; allocate sample counts by independent calibration of variance per cost. Test fixed and fitted allocations at matched charged CPU budgets, audit residual tails and use the same finite-map target. This is a proposed experiment, not an established speedup. The identity removes the systematic spatial bias in exact expectation when both levels are sampled without selection and all contributions retained.
