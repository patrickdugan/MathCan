# IX-QFT-22: Three-level spatial correction

**Decision: FAIL.** All four preregistered workloads completed. The three-level estimator did not clear the frozen efficiency gate, despite successful charged cost matching. It does not advance.

Parent: IX-QFT-21, 46d5742c74e5ed71a720f578baf1efa63628a2b0 (draft PR #346). The protocol was committed at 972100dec6de9d6f3f3c66bc35f464a69c1cf098; the pre-run clarification of the variance-of-cohort-mean metric at 2acfe99d043e67a221621f8a24edf02354f06cb7. The protocol uses independent randomized Sobol panels for G5, G7-G5 and F-G7, matched roots inside each difference, and a shared full classical trajectory within each matched evaluation. Both fixed controls use the same fused evaluation. No clipping.

## Results

Worst efficiency (minimum across both fresh cohorts), baseline/candidate variance-of-cohort-mean times charged runtime. Above 1 favors the candidate. The two full-chain baselines use independently scrambled panels; the block comparator uses smaller blocks than IX-QFT-21. Timing-only full-baseline allocation and variable panel counts implement the preregistered matching rule.

| Modes | Regime | ML roots | Single | Block | w5r4 | w7r8 |
|---|---|---|---:|---:|---:|---:|
| 129 | reference | 128/4/2 | 1.079 | 0.714 | 0.297 | 0.611 |
| 129 | stress | 32/16/2 | 1.645 | 0.339 | 0.869 | 0.088 |
| 257 | reference | 16/4/2 | 0.370 | 0.871 | 0.277 | 0.135 |
| 257 | stress | 64/32/2 | 0.571 | 0.829 | 0.161 | 0.073 |

Every comparison cost ratio (baseline/candidate) lay within [0.879,1.102], including the fixed controls. The gate requires >=2 against both full mirrors, >=1 against both fixed controls in each cohort, full cost matching, and a pooled bootstrap lower endpoint >1 against every comparator. All four workloads fail. Pooled ML efficiencies against w7r8 are 0.703, 0.378, 0.174, 0.243 respectively. All pooled intervals against the full mirrors include 1. The intervals are descriptive panel bootstrap estimates, not simultaneous confidence bounds. At 257 stress the block estimate is particularly unstable (pooled 86.57x, interval 0.299–528.88).

## Tail and kernel diagnostics

| Modes | Regime | Max abs G7-G5 | Max abs F-G7 |
|---|---|---:|---:|
| 129 | reference | 0.186497 | 0.012255 |
| 129 | stress | 17.536168 | 0.247944 |
| 257 | reference | 0.155781 | 0.005258 |
| 257 | stress | 96.304585 | 0.861340 |

These are maxima over the independent test samples actually used by each level, with unequal root counts; they are not matched-root tail comparisons. At 257 stress, the calibration maximum for G7-G5 was 11.1062, while the fresh maximum was 96.3046. The pilot-based variance guard did not eliminate the large-sample-tail failure. At 257 reference, the allocation chose just 16 G5 roots; its performance cannot be attributed solely to the intermediate residual. Eight calibration panels per level leave considerable uncertainty. The fixed seven-mode estimator retains the stronger pooled result in every cell.

Four-root diagnostic elapsed milliseconds, measured on the same stored paths (diagnostic timings only; small sample, Python/dispatcher overhead included):

| Modes | Regime | Path | G5 jets | G7 jets | Full jets |
|---|---|---:|---:|---:|---:|
| 129 | reference | 1.235 | 2.059 | 1.050 | 6.563 |
| 129 | stress | 1.903 | 1.117 | 1.966 | 9.572 |
| 257 | reference | 2.280 | 0.825 | 0.875 | 10.868 |
| 257 | stress | 3.830 | 1.226 | 2.350 | 16.594 |

The full-chain path remains a cost in every local response. Maximum direct inherited/fused discrepancy including telescoping arithmetic was 5.551115123125783e-17. No physical oracle, GPU, QPU, rigorous total error bound, or asymptotic advantage is claimed.

## Reproduction and verification

- 1,182 test panels; 3,034 distinct calibration/test component seeds; 102,504 calibration/test root evaluations (counting one root shared within a paired component once).
- 192.8353 s elapsed, including 11.0746 s warmup; peak RSS 338,120 KiB.
- Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1.
- `python verify.py --direct`: 23,763 checks passed, including direct comparison to the inherited kernel and regeneration of the first test panel of each arm in all four workloads.
- `python compact.py replay --raw receipts/run.json.gz`: 132 comparisons passed, zero discrepancy.
- `python compact.py replay`: rebuilds numerical values from seeds and restores original binary64 calibration/panel timings; full regeneration from seeds alone has not been run. A fresh timed experiment is `python run.py`; allocations are host dependent.
- `receipts/compact.json` is a byte-for-byte verified transfer of the original lossless timing ledger and endpoints. It does not retain every raw vector or per-component test timing. Original full gzip receipt (including raw calibration and residuals) is in the separate standalone archive, because direct git transport in the execution container failed at DNS resolution. Local IX-QFT-19 source was the exact evaluate prefix supported by the pinned runner; full inherited files are in this repository.

SHA-256: raw receipt `068420eb74ed0a49b644b0d2ac5f6d699513cf021c269eeb13efa0cf439000ab`; compact ledger `514c6b691630149e5fe03da25a8ba81384584e1aba16b29b1a4319a5c3380866`. Source hashes are in the standalone archive.

## Follow-up proposal (IX-QFT-23)

Test a fixed seven-mode base with a protected local-root floor of 128 and residual counts 2/4/8/16, using equal charged cost and independent pilot/test seeds. Include a fixed 9-mode alternative with the same finite-grid target and a shared-path diagnostic. Prespecify a larger tail audit independently of allocation selection; report uncertainty from independent Sobol scrambles. Retain the existing w7r8 arm and both full mirrors. The objective is to isolate whether avoiding the noisy G7-G5 term improves reproducible efficiency, and whether a wider window actually pays for itself. No IX-QFT-23 result is claimed.
