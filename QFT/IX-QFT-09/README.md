# IX-QFT-09: Variance-budgeted insertion-time integration

CPU-only development pilot following IX-QFT-08. The target is the same radius-two first-order Moyal correction under the finite-chain velocity-Verlet flow; the seven normalized observables and initial Gaussian are inherited from IX-QFT-06. No new quantum reference, spatial-tail certificate or perturbative remainder bound.

## Method and replay

From MathCan/QFT (with IX-QFT-06 present), run `python IX-QFT-09/experiment.py`, then `python IX-QFT-09/verify.py`. NumPy, SciPy and Numba are required. The original local archive additionally contains `receipts/run.json`, `receipts/run.log`, `receipts/verify.json` and `receipts/summary.csv`. The raw receipt hash below identifies the original run, since wall-clock times necessarily change on replay. `verify.py` checks a raw receipt, including recomputing its allocation and all metrics, and writes the audit.

For B=8 equal-mass strata and independently scrambled Sobol point sets in each, the estimator is the mean of eight stratum means, regardless of allocation. Its variance is the sum of the conditional stratum-estimator variances divided by B^2. For IID samples and linear per-path costs the continuous optimum under a fixed budget is m_b proportional to p_b sigma_b / sqrt(c_b). RQMC need not follow IID scaling. Here six independent scrambles at each of 16 and 64 paths per bin estimate the variance of the stratum means (trace across seven observables). The fitted power exponent is shrunk halfway to 1 and clipped to [.25,3]. Median stratum time at 64 paths estimates the linear cost. A DP sweeps 42 cost penalties, allocating exactly 512 paths in powers of two from 16 to 256, choosing the candidate with smallest predicted trace-variance times cost. Equal and fixed early-heavy allocations are also candidates. The fitted objective is a heuristic, and its trace variance differs from the evaluation metric, which uses the maximum per-observable between-scramble variance.

Four arms: joint-time 512-path scrambled Sobol, eight equal strata, fixed allocation (128,128,64,64,32,32,32,32), and adaptive allocation. dt=.025, J=.4. Fit on the two strong-coupling cases; freeze and transfer each corresponding allocation to the larger chain with lambda=.15. Two fresh cohorts of 12 scrambles per case, with disjoint seed ranges. Within each cohort, stratified arms use paired scramble seeds; each arm uses independent seeds across strata. Arm order rotates. Charge sample generation and solver evaluation; exclude one-time JIT warmup for all arms. Each 12-panel adaptive comparison is charged the full original fit, including on transfer, conservatively; single-use and no-fit-cost metrics also appear in the raw receipt. The fit cost is not charged to baseline arms. This is a development pilot, not a sealed preregistration.

## Outcome

Metric = (baseline max SD / candidate max SD)^2 times baseline total evaluation time / (candidate evaluation time + candidate fitting time). Values greater than 1 indicate improved observed efficiency. Gate: twofold charged efficiency versus joint and equal strata in both independent cohorts of the primary workloads.

| Case | N | lambda | t | Adaptive vs joint A/B | Adaptive vs equal A/B | No-fit-cost vs joint A/B |
|---|---:|---:|---:|---|---|---|
| 0 primary | 9 | .20 | 4 | .993/.330 | 1.212/.850 | 1.602/.525 |
| 1 primary | 13 | .20 | 8 | .456/.670 | .955/1.733 | .686/1.010 |
| 2 transfer | 13 | .15 | 4 | 1.265/1.044 | .410/1.443 | 1.953/1.649 |
| 3 transfer | 17 | .15 | 8 | 1.377/1.192 | 2.782/1.267 | 1.906/1.654 |

Gate fails. The modest transfer gains are consistent against joint sampling but below twofold; neither dominates equal stratification consistently at twofold. The fitting cost removes gains on primary workloads. The short-time fixed control reaches 1.78x vs joint in cohort A and .57x in B. Single-use costs are unfavorable. Pilot sizes are small and heavy-tailed response samples may distort fitted variance. Per-stratum cost scaling is approximate. No formal variance or quantum-error guarantee. No GPU/QPU used.

Fits: t=4 allocation (128,128,32,32,64,32,32,64), fit time .3920865740001318 s; t=8 allocation (256,32,128,16,32,16,16,16), fit time .7663508639998327 s. Recorded total elapsed 40.000425520000135 s; warmup 5.721208363000187 s; peak RSS 283396 KiB. 523 audit checks, 192 independent training stratum scrambles, 96 held-out base seeds (864 disjoint seed slots), 384 evaluated arm panels. Original raw receipt SHA-256: 9e9738e945d169f6c3df7c7022cd11189acfe2df843dfc243ee7d46e70be1a84.

Next candidate: split the initial Gaussian sample space by energy or response magnitude using known stratum weights, to address rare large derivatives that time stratification alone does not control. Test a frozen, inexpensive rule on fresh seeds and compare against joint-time Sobol at charged equal cost. Preserve the primary negative result.
