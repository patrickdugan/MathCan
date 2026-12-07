# IX-QFT-20: Asymmetric Sobol allocation

Parent: MathCan commit `011cb0374bad612fdc63382e1c29fa8206b01a64` (IX-QFT-19). The estimator uses the same finite-step, aligned-node radius-two leading Moyal response. It evaluates a single large local Sobol panel and an independent small paired full-minus-local residual panel. The expectation identity follows from linearity; finite-grid error and empirical variance remain. No clipping, new quantum reference, or formal total error certificate.

## Frozen pilot

See PROTOCOL.md and frozen.sha256. Five inherited workloads; 12 fresh panels per cohort, two cohorts, eight fixed width/residual-size candidates and two full-chain mirror baselines. Timing-only calibration, fully charged separately to every tested arm. Allocation uses power-of-two root counts, so matching is imperfect for the five-mode candidates in the weaker 13-mode short-time case. The primary gate requires efficiency >=2 against both baselines in all four primary workloads/cohorts, >=1 in both scaling cohorts, and all single-baseline charged cost ratios in [2/3,1.5].

| Arm | Worst primary | Worst scale | Cost screen | Advance |
|---|---:|---:|---|---|
| w5r2 | .224520 | 1.609863 | fail | fail |
| w5r4 | .376363 | 5.993681 | fail | fail |
| w5r8 | .418158 | .930380 | fail | fail |
| w5r16 | .645059 | 4.269015 | fail | fail |
| w7r2 | .337411 | 3.545594 | pass | fail |
| w7r4 | .130199 | 1.528706 | pass | fail |
| w7r8 | .439380 | 5.457106 | pass | fail |
| w7r16 | .410784 | 4.838913 | pass | fail |

Seven of eight candidates have efficiency >1 against both baselines in both 65-mode cohorts, but no candidate advances. The pilot had 1200 panels, 379392 cheap/baseline roots, 7200 residual roots, 787584 test insertion evaluations, 2560 distinct-design paired audit roots, and 3134 distinct component seed IDs excluding fresh verification and warmup. Runtime 90.6887 s elapsed including .1984 s common warmup; peak RSS 236672 KiB. The fresh direct kernel comparison has zero discrepancy within the inherited arithmetic. The numerical verifier checks receipt consistency, identities and pinned kernels, not an independent physical oracle. Main audit passed 31354 checks.

## Fresh scaling confirmation

After examining the pilot, select w5r4 and w7r8 by the two highest worst-case scaling efficiencies. This selection is exploratory. Freeze original counts (64 single, 64 block, 128 local plus 4 or 8 residual), charge full original calibration to each new cohort, and run two fresh cohorts of 24 panels per arm. No refitting and no change to the original gate. All confirmation seeds are disjoint from the archived pilot seeds.

| Arm | Single A | Single B | Block A | Block B |
|---|---:|---:|---:|---:|
| w5r4 | 5.643545 | 1.967143 | 9.104142 | 3.585091 |
| w7r8 | .631605 | 1.803145 | 1.018903 | 3.286207 |

Cost ratios (baseline/candidate) span 1.08656 to 1.36203, within the matching screen. The five-mode candidate beats both references in both fresh cohorts but falls just short of 2x in the weakest comparison. Seven-mode candidate fails to replicate consistently. Confirmation has 192 panels, 18432 cheap/baseline roots, 576 residual roots, 39168 insertion evaluations, 336 distinct component seeds and 2274 passed replay checks. Elapsed 11.2536 s. Combined 1392 test panels, 826752 test insertion evaluations and 33628 passed verification checks.

Independent 65-mode paired audit residual/full trace variance fractions are 0.000593317 (5 modes) and 0.000003219799 (7 modes). Maximum individual audit residual across all cases and widths is .2092493. Maximum archived test residual is .5502566 for width 5 and .01960783 for width 7. The largest reference marginal SE in the pilot is .264198; MSE against the finite independent reference is descriptive. The efficiency ratios are noisy estimates from small independent cohorts, not confidence bounds. Timing-dependent allocations may change on rerun. No GPU or QPU was used.

## Reproduce

From this directory inside MathCan/QFT, retaining the IX-QFT-19 dependency files, verify original bytes with `sha256sum -c SHA256SUMS`. If using the split repository bundle first run `python restore.py` to recover raw main receipts and the original ZIP. The ZIP contains the original source, protocols, checksums and receipts. `python verify.py` and `python verify_confirm.py` replay the archived results. To rerun, execute `python run.py`, record exit status in `receipts/exit`, then `python confirm.py`, record exit status in `receipts/confirm.exit`, and run both verifiers. Timing-dependent counts and receipts will change. The post-pilot confirmation script retains its fixed chosen candidate names. Python/NumPy/SciPy/Numba and the pinned inherited source files are required. No hosted CI result is asserted.

## Follow-up

Freeze w5r4 before a scale-specific experiment on 33,65,129 and 257 modes, with weak and strong late-time cases, more independent cohorts, and exact charged-cost controls. Measure kernel cost, residual tails and comparison with the same-root full-chain estimator separately. The present result justifies a scale-specific experiment, not a general advancement claim.
