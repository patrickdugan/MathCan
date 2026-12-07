# IX-QFT-23: protected spatial allocations

**Decision: FAIL all eight frozen advancement gates.** All four preregistered CPU workloads completed. The 257-mode reference workload strongly favors w7r2 and the 257-mode stress workload merits targeted confirmation of w9r2. The 129-mode workloads prevent global advancement.

Parent IX-QFT-22: 21ac8fb090dd77d9e00d08a38d28612c4d4ca487 (draft PR 348). Preregistration: d51cbd91d81e6b5a30c70f065f92aca68ea9dce0. Use the inherited finite-step radius-two leading Moyal response with dt=1/64, K=128. Reference (lambda,J,t)=(.15,.4,8), stress (.20,.48,12). Candidate G_w plus F-G_w uses 128 local roots and 2/4/8/16 independently scrambled paired residual roots; fixed widths 7 and 9. Two fresh cohorts of 32 panels per candidate; timing-only comparator counts selected before testing. Shared local panels within width are charged in full to each candidate. Same-width bootstrap preserves the shared index; all other arms are independent. No clipping. Cost metric uses variance of the cohort mean times charged compute time, includes all allocated calibration costs and excludes common JIT warmup, the independent diagnostic audit, record serialization and panel arithmetic outside timed evaluator calls.

| Arm | 129 ref | 129 stress | 257 ref | 257 stress | Full cost ratio min/max | Matched /16 |
|---|---:|---:|---:|---:|---:|---:|
| w7r2 | .850 | .266 | 9.947 | 2.578 | 1.035/1.162 | 16 |
| w7r4 | .816 | .258 | 9.527 | 2.461 | 1.003/1.116 | 16 |
| w7r8 | .765 | .238 | 8.837 | 2.280 | .930/1.035 | 16 |
| w7r16 | .671 | .211 | 7.772 | 1.954 | .823/.898 | 16 |
| w9r2 | .876 | .769 | 5.091 | 4.957 | .987/1.112 | 16 |
| w9r4 | .845 | .740 | 4.891 | 4.760 | .951/1.067 | 16 |
| w9r8 | .784 | .682 | 4.543 | 4.384 | .886/.993 | 16 |
| w9r16 | .696 | .604 | 3.992 | 3.784 | .789/.867 | 14 |

Each efficiency entry is the minimum of the four full-mirror comparisons (two cohorts, two baselines). 126/128 full comparisons meet [.8,1.25]. At 257 reference, w7r2 pooled efficiencies (descriptive panel bootstrap 95% intervals): single 10.329 [3.669,25.096], block 50.794 [4.651,157.889], w7r8 1.123 [1.116,1.130]. At 257 stress, w9r2: single 395.978 [1.802,1853.424], block 5.628 [1.662,19.302], w7r8 2.125 [.454,7.435]. The enormous stress single ratio is unstable. The w7r2/w7r8 paired pooled ratios are 1.110,1.126,1.123,1.138 across the four workloads, with descriptive lower endpoints >1 throughout. This primarily reflects cheaper residual sampling with nearly unchanged variance in the shared-local design. It does not establish universal adequacy of two residual roots. At 129 stress, the largest fresh width-seven residual was 11.928 versus independent audit maximum 1.062, a reminder that rare tails remain. The comparison against w7r8 at 257 stress is inconclusive for width nine. None of the arms satisfies the preregistered conjunction; all intervals are descriptive and not simultaneous bounds.

## Independent paired tail audit (24 x 64 roots per case)

| Modes/regime | Residual/full trace variance w7 | w9 | Reduction | Max abs w7 | w9 |
|---|---:|---:|---:|---:|---:|
| 129 ref | 1.52714e-6 | 6.90097e-10 | 2212.93x | .013813 | .000401 |
| 129 stress | 9.53979e-5 | 1.12316e-6 | 84.94x | 1.06205 | .159405 |
| 257 ref | 9.35141e-7 | 4.56991e-10 | 2046.30x | .019496 | .000604 |
| 257 stress | 1.91529e-4 | 2.38693e-6 | 80.24x | 2.24044 | .324300 |

Trace fractions are descriptive pooled root variance ratios. Full path shared by both local widths and F in audit. Independent panels, not IID roots within Sobol panels. Audit stores raw vectors, marginal fractions, panel mean SE, pooled absolute entry quantiles and top-one-percent absolute mass. No finite-grid physical oracle. Audit timing (seconds over all 1536 roots per workload):

| Modes/regime | Full path | G7 jets | G9 jets | Full jets |
|---|---:|---:|---:|---:|
| 129 ref | .477 | .373 | .413 | 2.130 |
| 129 stress | .758 | .574 | .657 | 3.298 |
| 257 ref | .843 | .371 | .417 | 3.903 |
| 257 stress | 1.316 | .563 | .635 | 6.271 |

All local responses still compute full trajectories. This limits any asymptotic claim. Four cases ran concurrently on distinct pinned cores (CPU quota four); per-case wall timing ratios can be affected by shared hardware and changing concurrent load. Direct replay error 0.0 in checked inherited comparisons. No GPU/QPU.

## Reproduction and verification

- 2,820 logical test panels; shared local evaluations counted once in 4,234 unique audit/calibration/test component seeds and 106,480 distinct roots; audit roots count once per matched full/local sample.
- 87.556 s wall including 5.043 s warmup, parallel per-case elapsed 37.590, 51.163, 58.522, 81.793 s. Python 3.13, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1.
- From QFT/IX-QFT-23, run `python run.py` for new timings and `python verify.py --direct` for its raw receipt. This run passed 40,336 checks. The verifier recomputes endpoints, seeds, allocations and residual identities; direct replay checks the first audit panel and first test components per arm per case. Original source uses the pinned IX-QFT-19 evaluate prefix in the portable archive; repository supports the complete pinned source. No AGENTS.md found at applicable paths.
- `python compact.py replay --raw receipts/run.json.gz` passed all 676 archived endpoint comparisons. Maximum relative error 1.886e-6 due to test timing microsecond and endpoint float32 quantization. `python compact.py replay --cases 0` regenerates a case from seeds; full seed-only replay has not been run. Original calibration times are binary64, and all four original allocation counts replay exactly. The compact ledger preserves timing and reported endpoints, not every numerical vector.
- Full raw receipt SHA-256: `3140c224d34777c85654bdf18f1835b5b36d09ffcdb900e0e7def08badd682e7`. Original raw vectors are in the separate standalone archive because direct Git transport is blocked by DNS resolution (`Could not resolve host: github.com`). Source, four compact ledgers and verification status committed via GitHub connector. No hosted CI result asserted until observed.

## IX-QFT-24 proposal (exploratory selection)

Freeze w7r2 and w9r2 after this screening result, plus w7r8 and both full mirrors. Target independent confirmation at 257 and 513 modes (129 reference/stress anchors); increase independent scramble counts to at least 64 per cohort and strengthen baseline allocation to avoid single-cohort outliers. Use common local roots across widths in a separate paired diagnostic to estimate variance of the local response and width increment, without biasing independent confirmation. Preserve raw residual extremes and full trajectory/jet time separately. No new results claimed; require fresh confirmation before a size-specific or general advancement claim.
