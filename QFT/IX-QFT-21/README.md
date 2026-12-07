# IX-QFT-21: fixed asymmetric Sobol scale ladder

**Verdict: FAIL frozen advancement gate.** Completed all eight CPU workloads; 1,536 test panels, 2,224 distinct component seeds, 176.8715 s including 7.8519 s warmup, peak RSS 315,016 KiB. No GPU or QPU used. The IX-QFT-20 result motivated this preregistered test but its original failed gate is unchanged.

Parent: 35a9614f2c60a5094f56c31d9172b056915433ea. Preregistration: d456eaa2ea8b074423918bc5998f39efd8939aec. Kernel and observable semantics inherited from IX-QFT-19. Candidate remains 128 local roots (width five) and four independently scrambled paired residual roots in every cell. Reference regime (lambda,J,t)=(.15,.4,8); stress regime (.20,.48,12). Two independently scrambled cohorts of 32 panels per arm; full timing calibration charged to each applicable cohort and arm. See PROTOCOL.md.

| Modes | Regime | Single A/B | Block A/B | Worst | Actual cost ratio range | Strict match all |
|---:|---|---|---|---:|---|---|
| 33 | reference | 3.095 / 23.783 | 2.801 / 4.279 | 2.801 | .984–1.035 | yes |
| 33 | stress | 2.432 / 3.935 | 4.580 / 5.672 | 2.432 | 1.002–1.022 | yes |
| 65 | reference | 2.099 / 1.399 | 6.682 / 7.815 | 1.399 | .953–.983 | yes |
| 65 | stress | .380 / 22.008 | .803 / 1.286 | .380 | .910–.966 | yes |
| 129 | reference | 1.330 / 2.500 | 3.032 / 1.830 | 1.330 | .790–1.121 | no |
| 129 | stress | 3.188 / 1.002 | 1.269 / .221 | .221 | .791–1.157 | no |
| 257 | reference | 3.337 / 31.324 | 1.545 / 3.950 | 1.545 | .923–1.329 | no |
| 257 | stress | 1.085 / .803 | 14.718 / 1.154 | .803 | .884–1.536 | no |

Efficiency is the reference/candidate ratio of max marginal sample variance times the charged runtime ratio. Cost ratios are baseline/candidate. Unmatched comparisons are descriptive only. No cell at 129 or 257 clears the preregistered conjunction. At 65 reference, all four point estimates exceed one, but the minimum is 1.399 and the pooled single-baseline interval crosses one. The original 65-mode confirmation used 64-root references; timing-only calibration on this host chose 32 roots for both baselines at 33/65, 16 single / 32 block at 129 and 257 reference, and 8 single / 32 block at 257 stress. Hence this is a new charged-cost test, not a fixed-baseline reproduction of IX-QFT-20. Where single and block each have 32 roots, their distributions are identical and their scrambles independent.

## Residual tails and equal-root kernel timing

| Modes | Regime | Audit residual/full trace variance | Max individual test residual | Full128/local128 timing |
|---:|---|---:|---:|---:|
| 33 | reference | 8.366e-5 | .0922 | 3.226x |
| 33 | stress | .001670 | 3.599 | 3.017x |
| 65 | reference | .000578 | .1164 | 2.639x |
| 65 | stress | .003196 | 9.376 | 2.638x |
| 129 | reference | .000214 | .1711 | 3.209x |
| 129 | stress | .002125 | 25.126 | 3.562x |
| 257 | reference | .000289 | .1502 | 3.590x |
| 257 | stress | .011169 | 6.994 | 4.388x |

The full and restricted response each propagate the full classical trajectory. The equal-root timing ratios measure whole kernel evaluations, not separately instrumented path and jet time. The restricted derivative response is cheaper, but the fixed four-root residual is sensitive to tails. No monotonic worst-efficiency improvement with chain length was established. Bootstrap intervals (2000 panel-level resamples, stratified by cohort, independently by arm) are descriptive and not simultaneous or rigorous uncertainty guarantees. Full bootstrap values and timings are in receipts/compact.json. No physical oracle or total quantum error certificate is claimed.

## Verification and replay

Local Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1. Original run: **20,783 checks passed**, including eight independent direct inherited-kernel comparisons. Compact replay using archived numerical values: 64 comparisons passed, max absolute discrepancy 2.7812e-5 from microsecond timing quantization. Regeneration from seeds for case 0: eight comparisons passed, max discrepancy 2.1285e-5. The compact replay for all eight cases from newly regenerated numerical values has not been executed.

Git clone with inherited files: run from QFT/IX-QFT-21. To reproduce the original reported statistics with original rounded timing data, run `python compact.py replay` (or `--cases 0` for one-cell smoke). A fresh timed experiment is `python run.py`; replay its raw receipt with `python verify.py --direct`. Timing-calibrated counts and efficiencies can vary on a different host. In a standalone local transfer, the exact IX-QFT-19 source prefix through evaluate is supported; the full gym.py Git blob was verified. In the repository, both complete inherited files are pinned by Git blob IDs. The local prefix was compared to the fetched source by byte length and FNV-1a; its SHA-256 is pinned in run.py. The local run did not import the remainder of IX-QFT-19.

The original raw gzip receipt SHA-256 is 92477d8277929b0bef786f5a2ba0d1dcbc01793f2ca4fdfb6260be4987f95b02. It is in the separate downloadable local archive; direct Git network access in the execution environment was blocked by DNS resolution. This branch archives the compact timing ledger, source, verification and exact raw checksum, but not the full raw gzip bytes. Compact ledger SHA-256 f681fe5b58e8058ef3ad978389eea0f9b6996b3371cb977a4dae86e61453e743, Git blob 5ca39e1f52c437987283ea59d688f3557f09dc4b. The compact ledger preserves original calibration and panel times rounded to microseconds, allocations, seed schedule (in code), reported outcomes and bootstrap statistics. It does not preserve component-level timings and raw vectors verbatim. Hosted CI status is reported separately.

## Next experiment (proposal only): IX-QFT-22

Use independent three-level telescoping correction, E[G5]+E[G7-G5]+E[F-G7], rather than continuing to treat four residual roots as universally adequate. Timing and variance calibration use disjoint seeds; freeze allocations before fresh testing. Compare to the existing w5r4, w7r8 and full single/block arms, with additional short full-panel counts to bracket feasible costs. Keep all roots, no clipping. Require fresh confirmation at 129/257 in both regimes before any scale-dependent advancement claim. Separate full classical path time from jet contraction time in a diagnostic pass. No new experiment results are asserted here.
