# IX-QFT-12: Conditional insertion-time integration

CPU-only development pilot following IX-QFT-11 (MathCan `05a390b2afff8b5ce2dafb5637ae0ec495817eff`). Four oscillator-chain workloads, seven local observables, five insertion sites. The target is the leading Moyal correction of the **fixed-step** velocity-Verlet flow with dt=1/64, averaged over the 128 midpoint insertion nodes. It is not the earlier continuously sampled insertion-time split-step target, and it is not exact quantum dynamics. The frozen development protocol and code are in `PROTOCOL.md`, `experiment.py`, and `frozen.sha256`.

## Method

At fixed initial Gaussian coordinates Z, compute the full classical trajectory once. Each insertion node reuses its suffix, launching the inherited third-order tangent jet at each of the five insertion sites. For `joint`, sample one uniform node of the 128-node target per root. For `k2` through `k32`, integrate on K deterministic equally spaced midpoint nodes, with 512/K roots and K nodes per root. Total insertion count is 512 per test panel; K-node rules need not have the same numerical expectation as the reference. All roots and rare responses are retained. Independent scrambled Sobol panels use the inherited Gaussian coordinate order. Rotate arm order; charge full panel elapsed runtime including sampling, shared classical paths, jets, reductions and diagnostics; exclude common warmup. Efficiency is worst marginal between-scramble variance times total panel runtime for joint divided by the corresponding quantity for candidate. Reference quadrature differences are paired on identical roots; the screen is max over the seven observables of |mean difference| + 3 empirical SE. The screen is descriptive and is not a rigorous confidence bound or continuous-time error guarantee.

## Outcome

All five deterministic rules fail the combined advancement gate (>=2x on both primary cohorts of both cases, >=1x on all transfer cohorts, screen <=.005 for all workloads). The two-node rule passes the efficiency part by missing important insertion-time response structure. Only K=32 passes all four bias screens. K=64 is accuracy audit only.

| Case (N, lambda, J, t) | K=2 eff A/B | K=4 eff A/B | K=8 eff A/B | K=16 eff A/B | K=32 eff A/B |
|---|---:|---:|---:|---:|---:|
| 9,.20,.4,4 | 8.85/20.68 | .71/.90 | .46/.31 | .23/.18 | .13/.24 |
| 13,.20,.4,8 | 7.61/11.24 | 4.33/4.71 | .29/.82 | 2.51/.68 | .40/.65 |
| 13,.15,.4,4 | 32.45/21.98 | .77/.72 | .82/1.41 | .29/.47 | .71/.36 |
| 17,.15,.4,8 | 9.48/19.01 | 1.79/5.68 | .33/.94 | .52/1.83 | .22/.49 |

| K | Worst primary efficiency | Worst transfer efficiency | Maximum paired screen |
|---|---:|---:|---:|
| 2 | 7.6099 | 9.4785 | .633674 |
| 4 | .7108 | .7175 | .474185 |
| 8 | .2888 | .3289 | .403171 |
| 16 | .1808 | .2906 | .012209 |
| 32 | .1253 | .2181 | .003168 |
| 64 | audit only | audit only | .000649 |

Estimated aggregate conditional time variance share (sum of marginal conditional time variances divided by sum of time plus between-root variances) is 74.0%, 84.3%, 69.7%, 74.7%, respectively. These are descriptive estimates from 128 initial roots per workload and 128 nodes; late-time rare responses can strongly affect them. They do not imply a QMC variance-reduction guarantee. Shared path evaluation at aligned insertion nodes agrees exactly with the inherited variable-split kernel on the 512 audit roots; fresh 8-node audit also passes. The maximum paired mean grid-vs-continuous split discrepancy is .017575 (strong late case); the corresponding max of |mean|+3 empirical SE is .095276. At the same continuous insertion times, comparing dt=1/64 with prior dt=.025 gives maximum paired mean gap .0004322. Neither establishes convergence to continuous dynamics. K=32 median panel speed is about 22–27% faster in elapsed time than joint, but worst marginal variance increases as the number of independent roots declines. The 128-node reference itself is a discrete target, not an exact time integral.

## Reproduce

From MathCan/QFT with the pinned IX-QFT-06 directory:

```sh
cd IX-QFT-12
sha256sum -c SHA256SUMS
python experiment.py
python verify.py
```

Re-running the experiment changes wall-time receipts; original checksums are for the archived run. NumPy, SciPy and Numba required. `verify.py` independently replays archived summary statistics, seed uniqueness, node counts and ranges, frozen source hashes, bias and efficiency gates; it also evaluates fresh harmonic-zero and aligned-node kernel controls. 5968 checks passed, 608 distinct evaluated panel seeds (576 test panels and 32 paired audit panels), 294912 test insertion evaluations plus 132096 paired audit evaluations, including three inherited split-map evaluations per audit root. Main elapsed 68.006 s including 4.536 s common warmup, peak RSS 295272 KiB. No GPU or QPU. Raw compressed receipts retained. Verification does not reproduce the full expensive run, establish a formal certificate, or independently rederive the inherited tangent kernel. No external preregistration, new quantum reference, or hosted CI claimed.

## Follow-up: unbiased conditional time control variates

For the 128-node target, build a cheap deterministic piecewise interpolant g(Z,u) from a few response evaluations. Compute its exact discrete average gbar(Z) over the 128 nodes; draw an independent uniform node U and use f(Z,U)-g(Z,U)+gbar(Z). Conditional expectation equals the target even when the interpolant is inaccurate. Compare against joint and paired antithetic grid nodes; charge all extra response evaluations, test fresh independent scrambles and preserve the fixed-grid/continuous distinction. Coarse quadrature bias is no longer a gate for the corrected estimator, although finite-step error and rare-response variance remain. Evaluate fixed low K and retain all samples. No new experiment claimed here.
