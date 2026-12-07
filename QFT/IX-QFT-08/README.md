# IX-QFT-08: Training-free derivative balancing and insertion-time stratification

CPU-only follow-up to IX-QFT-07. Target: radius-two first Moyal correction to the same seven observables under the finite-chain velocity-Verlet flow. This study does not estimate the spatial-tail or quantum perturbative remainder.

## Derivative policy

For fixed insertion time s and site i, let D = partial/partial p_i, A be the terminal observable composed with the forward flow from s to t, and S_k = (D^k rho_s)/rho_s, with S_0 = 1. The four conditional expectations E[x_i (-1)^k S_k D^(3-k) A] agree by integration by parts, subject to decay and integrability. The finite-step symplectic maps used here are invertible and volume-preserving; density scores are evaluated by differentiating the inverse map. The identity motivates changing k as a function of s alone. Neither a time-only deterministic partition nor uniform time stratification changes the conditional expectation of the continuous target. Discretization of the flow, finite samples, and finite floating-point arithmetic still affect the numerical estimator.

Choose k in {0,1,2,3} to minimize max(k*s, (3-k)*(t-s)). The real-valued minimizer is 3*(1-s/t); the integer minimax rule is evaluated at eight equal-bin midpoints, resolving ties toward smaller k. The frozen policy is [3,3,2,2,1,1,0,0]. No fit is used. The heuristic ignores score magnitudes, derivative amplification rates, and cancellations, so this is not a variance bound. Partial jets retain only the needed orders in the propagation loop. Forward and backward arrays retain three rows for compatibility with IX-QFT-06; the inexpensive terminal derivative/score routines still compute all entries.

## Reproduction

From MathCan/QFT with IX-QFT-06 present:

```
python IX-QFT-08/experiment.py
python IX-QFT-08/confirm.py
python IX-QFT-08/verify.py
cd IX-QFT-08 && sha256sum -c SHA256SUMS
```

Python with NumPy, SciPy and Numba is required. The four fixed pilot cases use 12 scrambled Sobol panels of 512 trajectories each, dt=.025, J=.4, and independent seed ranges per workload. The two primary cases are (N,lambda,t)=(9,.2,4),(13,.2,8); the transfer cases are (13,.15,4),(17,.15,8). Four arms: joint-time forward, joint-time balanced, eight independent equal-size time strata forward, and stratified balanced. Strata each have 64 paths, separately seeded scrambles, and weight 1/8. The seed schedule is deterministic, matched across estimators within sampling design. All timing includes sample generation and estimator calls, with rotating arm order; JIT warmup excluded. Confirmation on the two promising short-time stratification cases was selected after viewing pilot results. It uses 16 fresh scrambles each and the previous IX-QFT-06 forward kernel for both arms. This is a development pilot, not a sealed preregistration.

## Results

Cost-adjusted efficiency = (maximum between-scramble SD across seven observables)^2 times median runtime of raw divided by the corresponding product for the candidate. Max SD is descriptive, not a simultaneous confidence bound or absolute-error certificate. The new partial-jet code is used for all four pilot arms, including raw. Confirmation instead uses the prior optimized forward kernel.

| N | lambda | t | Raw max SD | Balanced max SD | Stratified raw max SD | Balanced efficiency | Stratified raw efficiency | Stratified balanced efficiency |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | .20 | 4 | .0241329 | .1504868 | .0143460 | .0273 | 2.4766 | .0325 |
| 13 | .20 | 8 | .2487779 | .5082216 | .2180421 | .2569 | 1.1451 | .3886 |
| 13 | .15 | 4 | .0149030 | .0885039 | .0093974 | .0327 | 2.1728 | .0916 |
| 17 | .15 | 8 | .0545756 | .3504078 | .1090072 | .0261 | .2313 | .0101 |

| Confirmation N | lambda | t | Raw max SD | Stratified raw max SD | Efficiency |
|---:|---:|---:|---:|---:|---:|
| 9 | .20 | 4 | .0246978 | .0251339 | .83954 |
| 13 | .15 | 4 | .0126854 | .0080937 | 2.00095 |

The primary derivative-balancing gate fails. The highest raw stratification improvement in the pilot does not replicate, and the weaker short-time case replicates at approximately 2x (too close to the threshold to claim a stable twofold gain). Late-time transfer fails. These results support further study of time sampling, not advancement of a general policy. Heavy-tailed score/response products and only 12 or 16 scrambles per panel limit interpretation; timing is machine-specific. No training cost, GPU, or QPU. No new tensor-network or quantum reference. No formal Lean proof. The partial jet check compares to the inherited kernel, rather than independently proving the score identity or timestep accuracy.

## Audit

90 receipt/kernel checks pass. The 32 full-horizon comparisons across four cases, two timesteps, and all four derivative orders match IX-QFT-06 exactly on 32 fresh paths per case; a half timestep here checks equivalence between implementations, not convergence to the continuous target. 80 unique base scramble seeds, 192 pilot arm panels plus 64 confirmation arm panels, each with seven correction observables. Peak recorded pilot RSS 307276 KiB. Raw results, timings, seeds, summary metrics, and checksums are archived.

## Next: variance-budgeted time integration

For independent IID strata of mass p_b, conditional variance sigma_b^2, per-path cost c_b and allocation m_b, the stratified estimator variance is sum_b p_b^2 sigma_b^2/m_b. Under a linear cost budget the continuous optimum is m_b proportional to p_b sigma_b/sqrt(c_b). This exact IID optimization is not a guarantee for scrambled Sobol estimators. A later pilot should estimate between-scramble variation at multiple powers of two, choose allocations on independent training samples, charge training and sample generation, and test against joint-time Sobol, equal strata, and a fixed allocation control. Keep the late-time transfer failure visible. No allocation experiment has been completed here.
