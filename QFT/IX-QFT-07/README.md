# IX-QFT-07: Variance-minimizing derivative partitions

CPU pilot following IX-QFT-06. Target: radius-two first Moyal correction for the same seven observables and the finite-chain discrete velocity-Verlet flow. No quantum-reference or remainder claim.

For fixed insertion time, the four integration-by-parts representations have equal expectations under the transported density when decay and integrability conditions hold. Any deterministic time-bin mixture with weights summing to one therefore preserves this expectation. We fit separate convex weights for each observable in eight equal insertion-time bins by minimizing the sample covariance quadratic form, adding a 5% diagonal ridge plus a small identity ridge and enumerating all nonempty active sets. This within-bin objective is a proxy for randomized-QMC estimator variance. We compare to the direct third derivative and the IX-QFT-06 discrete moment policy fitted on the same training data. The mixture evaluates all four forms; costs include draws, the full evaluation and weighted combination. Each arm is timed separately except the mixture reuses the all-order call as its standalone evaluation. Training is charged separately; JIT warmup is recorded but excluded from amortized and one-shot ratios. No extrapolation of runtime to other machines.

## Protocol

Run from an expanded MathCan/QFT directory containing IX-QFT-06:

```
python IX-QFT-07/experiment.py 0
python IX-QFT-07/experiment.py 1
python IX-QFT-07/verify.py
```

Two development workloads: N=9, lambda=.20, J=.40, t=4 and N=13, lambda=.20, J=.40, t=8. Each uses 6 independent training scrambles, 12 fresh primary scrambles, 8 additional confirmation scrambles and 8 transfer scrambles, 512 paths per scramble, dt=.025. Transfer changes both N (+4) and lambda (.15); no refit. Seeds are disjoint within each workload; matched across arms and reused across physical workloads, so the latter are not independent trials. The choice of convex regularization, training size and transfer roster is a pilot design, without an external sealed preregistration. Each fresh panel uses frozen weights. The seven observables are those of IX-QFT-06.

## Results

Metric: maximum across seven observables of between-scramble SD. Cost-adjusted efficiency = raw max SD squared times median raw runtime, divided by candidate max SD squared times median candidate runtime. One-shot ratio additionally charges entire training time. This is descriptive, not a simultaneous confidence bound, and does not ensure a given absolute error.

| Workload | Raw SD | Discrete SD | Mixture SD | Mixture vs raw (amortized) | Mixture vs discrete | Mixture vs raw (one-shot) |
|---|---:|---:|---:|---:|---:|---:|
| t=4 primary | .024726 | .028358 | .014361 | 1.697 | 2.322 | .227 |
| t=4 confirmation | .017786 | .018935 | .010198 | 1.731 | 2.106 | .235 |
| t=4 transfer | .013424 | .023833 | .014067 | .565 | 1.763 | .088 |
| t=8 primary | .196721 | .262493 | .186178 | .602 | 1.006 | .092 |
| t=8 confirmation | .177745 | .222788 | .094983 | 2.168 | 3.028 | .309 |
| t=8 transfer | .063183 | .087263 | .051299 | .896 | 1.591 | .149 |

The primary twofold efficiency gate versus raw fails at t=4, including confirmation. The late-time confirmation exceeds 2x but the primary panel does not; no stable late-time advantage. Transfer fails to beat raw on both workloads. All one-shot ratios are below one. Training cost: .415 s and .939 s. Warmup: 4.774 s and 5.048 s. Total measured execution including warmup: 25.59 s. Maximum recorded peak RSS ~279 MiB. 56 held-out scramble panels and 12 training scrambles. GPU/QPU usage zero. The small scrambled-QMC panels, long-time heavy tails, fixed timestep, and shared seeds across workloads limit inference. No new independent quadrature, quantum reference, certified error bound, Lean proof or general scaling claim. Prior IX-QFT-06 identity verification is inherited. Audit checks stored receipts and recomputes metrics; it is not an independent reexecution.

Suggested next: optimize partial jets; compare frozen randomized estimator mixtures and direct minimization of between-scramble covariance using larger independent training sets, with setup costs charged. Keep failed primary and transfer gates visible. A post hoc t=8 confirmation alone is insufficient to advance.
