# IX-QFT-14: Variance-aware antithetic matching

CPU-only development pilot stacked on MathCan `87dcf0ad9e954eb3f8e4a62b270deeeb77e48831`. Same radius-two first Moyal correction, four finite oscillator-chain workloads, seven observables, fixed-step velocity-Verlet map with dt=1/64, and uniform distribution over the 128 aligned midpoint insertion nodes as IX-QFT-12/13. No continuous-time or exact quantum claim. `PROTOCOL.md` and `run.py` were hashed before the run. The protocol's wording "16 independently scrambled roots" means 16 roots in ONE independently seeded Sobol scramble per primary case, separate from all test and audit seeds; the 16 roots within that scramble are dependent. Audit uses one independently scrambled panel of eight roots per case.

## Method

For a fixed initial state Z, write f(Z,u) for the 7-component response at node u and h(Z,u)=f(Z,u)-mean_v f(Z,v). Given the 16 training roots, construct a complete undirected 128-node graph with edge weight E_train ||h(Z,u)+h(Z,v)||². A perfect matching defines a fixed-point-free involution pi. The paired response is (f(Z,U)+f(Z,pi(U)))/2. Its mean over uniform U equals the original discrete conditional mean for EVERY Z, regardless of training quality. Its aggregate conditional marginal variance on the fit roots equals the sum of the 64 selected edge weights divided by 256. NetworkX floating-point minimum-weight matching is used, with independent cost replay and exhaustive 8-node subgraph controls; this is not an exact global optimality certificate. The training objective is the trace of conditional covariance, while the efficiency gate uses the largest marginal between-scramble variance, so training and evaluation objectives differ.

The joint baseline uses 512 independent-design Sobol roots with one insertion evaluation per root. The three paired arms (mirror, fixed random perfect matching, learned) use 256 roots and two evaluations per root; all use 512 evaluations per panel, common base seeds across arms and separate seeds across rows. Two cohorts of 12 rows per workload. Fit on the two primary cases, then reuse the frozen matching by time on the two transfer cases. Every evaluated response enters the mean; no trimming. Runtime includes sampling, path, all jets and reductions. Charge full source fitting cost to each learned cohort, including transfer; exclude common warmup and separately charged diagnostic audit overhead from efficiency comparisons. Efficiency = maximum marginal sample variance across 12 independent scrambles times summed runtime of reference divided by the analogous candidate product (with fit charged for learned). Advance requires >=2x vs joint AND mirror on every primary cohort, >=1x on every transfer cohort. These are descriptive pilot ratios, not confidence intervals.

## Results

**Advancement gate failed.** Worst fully charged primary ratio against either baseline 0.197364; worst transfer 0.150444. Both training objectives improve, but held-out efficiency is inconsistent, even at inference-only cost. Training cost (enumeration + optimization) is 0.9901 s at t=4 and 1.4527 s at t=8; the graph solver alone consumes 0.8580 s and 1.0774 s. Relative training edge cost reductions vs mirror are 60.3% and 16.2%. Independent audit conditional aggregate variance ratios (relative to joint) are below; the eight audit roots per workload are too few for reliable generalization claims.

| Case N, lambda, J, t | Mirror | Random | Learned |
|---|---:|---:|---:|
| 9,.20,.4,4 | .25290 | .47289 | .27042 |
| 13,.20,.4,8 | .40141 | .55933 | .37574 |
| 13,.15,.4,4 | .23573 | .47824 | .26096 |
| 17,.15,.4,8 | .37863 | .56354 | .32311 |

| Case | Inference-only vs joint A/B | Inference-only vs mirror A/B | Fully charged vs joint A/B | Fully charged vs mirror A/B |
|---|---:|---:|---:|---:|
| 9,.20,.4,4 | .693/.753 | .583/.957 | .235/.254 | .197/.323 |
| 13,.20,.4,8 | 1.465/.459 | 2.649/.513 | .684/.210 | 1.237/.235 |
| 13,.15,.4,4 | 1.500/.702 | 1.627/.986 | .602/.271 | .653/.381 |
| 17,.15,.4,8 | .294/3.330 | 1.206/1.105 | .150/1.740 | .617/.577 |

## Verification and reproducibility

From MathCan/QFT with IX-QFT-06 and IX-QFT-12 present, `cd IX-QFT-14 && sha256sum -c SHA256SUMS` checks original bytes. `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify.py` replays 2,967 checks, including inherited Git blob pins, direct pair-sum cost construction, matching validity and objective replay, exhaustive small-graph matching, 102 unique archived base seeds, frozen transfer, equal evaluation counts, all reported cohort statistics, independent fresh harmonic-zero and conditional identity controls. Max conditional mean discrepancy 3.552714e-15. `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python run.py` reproduces the pilot (elapsed timings differ, then set `receipts/exit` to 0 after a successful run and rerun verifier). Requires Python, NumPy, SciPy, Numba, NetworkX; see run receipt for environment. Original run 36.06 s elapsed including .239 s warmup and separate audit; peak RSS 239352 KiB (233.74 MiB). 384 test panels, 196608 test insertion evaluations; 4096 fit and 4096 independent audit insertion evaluations; 1024 warmup evaluations excluded. No GPU/QPU. Raw fit/audit enumerations, floating cost matrices, matching maps, panel means, per-panel maxima and timings are archived. Local audit passes; no hosted CI or Lean result claimed. Independent roots within a scrambled Sobol panel are not IID. No formal error certificate or new quantum reference. A finite collection of small cohorts cannot establish asymptotic efficiency. The small training sample, objective mismatch, and rare-response instability all limit interpretation.

## Follow-up: backward observable-jet sweep

Variance reduction has repeatedly failed to deliver robust charged improvements. Instead attack cost per full conditional integral. For a discrete symplectic step F and terminal observable A, propagate gradient, Hessian and symmetric third derivative of A composed with the suffix map backwards once per initial state. Chain rule gives insertion momentum third derivatives at every grid node. Sparse kick/drift structure may permit reusable updates; dense third-order tensors can be expensive, so compare exact local-chain implementation and measured memory against repeated forward jets first. Test all seven observable jets against the pinned kernel at every aligned node on fresh states, charge terminal initialization, tensor transport, reductions and sampling; target the same fixed-grid conditional integral. Full forward-reference and refinement controls remain necessary. No new backward solver is claimed here.
