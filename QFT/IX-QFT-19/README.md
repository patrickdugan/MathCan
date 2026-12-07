# IX-QFT-19: Unbiased sparse spatial control variates

CPU-only development pilot stacked on MathCan `90f9c25e300394b950ee3db871c85e8c5dbb75ed`. Same fixed-step velocity-Verlet flow (dt=1/64), seven local observables, five insertion sites, and 128 equally weighted aligned insertion nodes as IX-QFT-12–18. The target is the finite-grid leading Moyal correction, not continuous-time or exact quantum dynamics. Source pins and the frozen protocol are in `run.py`, `PROTOCOL.md`, and `frozen.sha256`.

## Method

A mirrored pair of uniformly selected nodes gives F, the full-chain response. G evaluates the same pair on the exact full-chain classical path but restricts derivative propagation to five or seven central sites. For independent cheap and residual sample groups, E[G]+E[F-G]=E[F] for any fixed window. F and G inside each residual share initial states, path, terminal coordinates and insertion nodes. This exact expectation identity needs the existence of the relevant integrals; no clipping, trimming or state rejection is used. In floating point, the implementation is an approximation to that discrete mathematical target.

The IID proxy variance of the sum is sigma_G²/N_G + sigma_R²/N_R. Six independent 32-root Sobol blocks per component supply root-level sample variance and elapsed block cost. Search integer counts of independent 32-root blocks under the nominal .12 s budget per panel less component fit cost/12. The objective minimizes the largest marginal IID-proxy variance. This proxy is not a scrambled Sobol variance formula, and 32 roots inside a scramble are dependent. Every chosen allocation uses one residual block. Full mirror baseline uses 32-root blocks, and a second baseline uses one power-of-two Sobol panel. Both are fully charged for baseline calibration; candidates charge their component calibration and measured optimizer overhead. Exclude common JIT warmup and diagnostic reference audit from operational comparisons. Rotate order; 2 cohorts of 12 independent panel estimates for each of five workloads. Independent same-workload audit has eight 128-root panels; post-pilot audit has four fresh 128-root panels. All test seed groups are disjoint from fit/audit for their own workload.

Gate: >=2x charged worst-marginal between-panel variance efficiency against both mirror baselines in every primary cohort, >=1x on each scaling cohort, charged cost ratio vs block mirror in [2/3,1.5]. The independent reference MSE is descriptive because reference uncertainty remains substantial. For unbiased mathematical estimators the variance is MSE against the true target; direct MSE against a finite reference adds reference noise. No sample counts or thresholds were tuned using test outcomes.

## Results

**Both candidates fail advancement.** All block-mirror charged cost ratios fall in [.8365,1.1598]. The worst primary efficiency against either baseline is .388986 (cv5) and .241842 (cv7); worst scaling efficiency is .220379 and .426364 respectively. The strong late-time cv5 case improves in both cohorts versus block mirror and single mirror, but falls below the 2x threshold against block mirror. Large cohort-dependent ratios on 17- and 65-mode cases do not replicate consistently.

| Case (N,lambda,J,t) | cv5 vs block A/B | cv5 vs single A/B | cv7 vs block A/B | cv7 vs single A/B |
|---|---:|---:|---:|---:|
| 9,.20,.4,4 | .811/1.174 | 1.880/.419 | .343/.826 | .795/.295 |
| 13,.20,.4,8 | 1.641/1.144 | 2.338/2.152 | .803/1.072 | 1.145/2.017 |
| 13,.15,.4,4 | 1.589/.492 | .910/.389 | 1.252/.580 | .717/.459 |
| 17,.15,.4,8 | .530/2.674 | .699/7.455 | .242/3.134 | .319/8.738 |
| 65,.15,.4,8 | 1.624/7.105 | .220/4.435 | 9.103/.683 | 1.235/.426 |

Residual trace variance relative to full paired root response (descriptive sample ratios):

| Case | cv5 initial/fresh | cv7 initial/fresh |
|---|---:|---:|
| 9,.20,.4,4 | 1.923e-7/4.622e-7 | 7.472e-13/2.252e-12 |
| 13,.20,.4,8 | 1.140e-4/5.967e-5 | 5.446e-7/2.829e-7 |
| 13,.15,.4,4 | 5.295e-7/1.072e-6 | 2.548e-12/4.710e-12 |
| 17,.15,.4,8 | 2.606e-4/1.901e-4 | 2.634e-6/8.616e-7 |
| 65,.15,.4,8 | 7.903e-5/2.307e-4 | 4.244e-7/1.665e-6 |

Largest absolute residual .25441949 (cv5) and .06039276 (cv7) across original/fresh audits. The supplemental 65-mode seven-site variance fraction is 1.665e-6. Tiny residual variance does not guarantee a negligible maximum error, reliable root-wise error screen or asymptotic gain. Largest empirical reference SE is .084684. Marginal sample variances fluctuate across small cohorts; no confidence interval on efficiency or true error bound. The near-zero residual does suggest trying a larger single Sobol cheap panel and smaller residual blocks, instead of allocating many independent small blocks and charging a minimum 32-root residual. This is a proposed follow-up, not a result.

## Audit and reproducibility

Original launch completed in 66.982 s including 5.647 s warmup; peak RSS 332200 KiB (~324.4 MiB). 480 test panels, 174336 initial roots, 364032 test insertion-node evaluations counting both full and local on residual samples, 4800 component calibration roots, 5120 distinct-design paired audit roots (two window widths evaluated). The main verifier passed 19147 checks after correcting its assumption of globally unique seed numbers; the first failure is preserved. Original schedule reuses 20 numeric seeds across different workloads (audit of one case and fit of the next), though fit/test/audit are disjoint within each workload. This could correlate across-workload outcomes and is disclosed. The first supplemental attempt also caught a seed overlap before executing; its log is preserved. `confirm_audit.py` uses a new disjoint seed range starting at 30000000 and passed 80 runtime checks on 20 fresh panels (2560 roots); `verify_confirm.py` replayed 378 more checks. No main outcomes or fit counts changed. Max fresh full-width/same-window kernel discrepancy 1.776e-15; harmonic-zero, full-width residual and uncoupled controls passed. Independent allocation enumeration checks the chosen counts. No GPU/QPU use. No formal proof, continuous-time error certificate, new quantum reference or hosted test claimed.

From the MathCan QFT directory, recover the original archive and receipts using `python IX-QFT-19/restore.py` if using the split repository bundle. Alternatively extract the original local ZIP into `QFT/`. Then:

```sh
cd IX-QFT-19
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify_confirm.py
```

Re-execute using `python run.py`, record its exit code in `receipts/exit`, then `python confirm_audit.py` and the verifiers. Wall-time-based allocation may change on rerun, as will receipts and original-byte checksums. The archive preserves the original results. The verify scripts check receipt arithmetic, seeds, allocation and fresh numerical controls, not a full rerun of the benchmark. Dependencies: NumPy, SciPy, Numba. See receipt for runtime versions.
