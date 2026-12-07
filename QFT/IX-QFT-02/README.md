# IX-QFT-02: Perturbative Moyal trajectory gym

Standalone CPU-only pilot extending IX-QFT-01. No QPU, GPU, Lean proof, repository integration or complexity result. Parameters and development/holdout split were chosen by the assistant. The split was encoded before the run; it is neither statistically independent at the observable level nor externally sealed.

## Reproduction
Python 3 with NumPy/SciPy. From this directory:

```
sha256sum -c SHA256SUMS  # verify archived artifacts before rerunning
python gym.py | tee receipts/run.log
python audit.py | tee receipts/audit.log
```

`reference.py` is copied from IX-QFT-01. Units m = omega = hbar = 1. Initial Wigner Gaussian has mean (1.5, 0.5) and covariance I/2. H = (p^2+x^2)/2 + lambda*x^4/4. Nine observables as in IX-QFT-01 (x/2, p/2, x^2/4, p^2/4, p^3/8, four characteristic functions). Development lambdas 0,.05,.2,.8; holdout .025,.1,.35,.6. Four checkpoints .5,1,2,4. Errors are absolute complex differences or maxima over the panel. Neither probabilities nor state distances.

## Methods
The Moyal generator is L0 = -p d_x + (x+lambda*x^3)d_p and L2 = -(lambda*x/4)d_p^3. Introduce a formal parameter theta multiplying L2, holding the initial distribution fixed. W(theta)=W0+theta W2+theta^2 W4+...; physical evaluation at theta=hbar^2=1. W2 and W4 start at zero. Strang splitting between drift and kick, Fourier shears, triangular Taylor multiplication of the kick through depth two. Grid 96^2, dt=.02 and 160^2, dt=.01 on [-9,9) x [-12,12). Full Wigner control uses exponential kick instead of polynomial. The quantum oracle uses split-step wavefunction grids 384 and 512, dt=.005 and .0025. Wavefunction refinement is empirical only.

The first correction can also be estimated by integration by parts in the first Duhamel insertion: lambda/4 times the integral over s of E[x_s d_{p_s}^3(A o Phi_{t-s})(z_s)]. Third derivatives propagate through discrete velocity-Verlet using analytic chain rules. Scrambled Sobol integrates over initial x,p and uniform insertion time. Two sampling resolutions: 2048 and 8192; dt <= .02/.01. Audit uses two independent 16384-point scrambles at t=4 for lambda=.1,.2,.8; an additional 256^2 grid at dt=.01, plus finite-difference derivative checks. Broader, finer refinement attempts were interrupted by runtime limits; archived audit is the narrower completed run.

## Controller
Reference-free empirical monitor at depth j=0 or 1: multiplier times (coarse/fine disagreement at depth j + magnitude of next increment + coarse/fine disagreement at depth j+1). Select lowest eligible j; otherwise use full wavefunction fallback. Multipliers 1,2,4,8 selected using zero observed dev false accepts, default 16 otherwise. Actual multiplier 1 for all tolerances. Depth 2 cannot be accepted by this monitor because depth 3 was not calculated. Replay for all nine observables jointly and separately. Computing the increment requires evaluating an additional depth. Monitor and fallback costs are charged: both complete hierarchy runs plus one lean wavefunction run for each lambda with any fallback at the selected tolerance. This is an offline measured-component cost replay, not a timed online adaptive implementation; timings exclude controller bookkeeping, process startup, and calibration overhead, which only add costs. Shared checkpoint work is charged once per lambda. No speedup claim.

## Findings and limitations
- 32 lambda-time panels, 864 depth/observable comparisons; 96 joint controller choices; 864 individual observable choices. Repeated times and observables are correlated.
- Seven of eight numerical gates passed; full Wigner agreement gate failed (strong coupling) even after selected refinement. Mass preservation alone is insufficient. The direct wavefunction refinement remained small. Grid derivatives amplify high-frequency/edge errors, so huge higher-order errors at strong coupling are numerical failures, not measured exact Taylor coefficients. The high-coupling trajectory estimator also has large between-scramble disagreements; no reliable strong-coupling perturbative remainder conclusion.
- At lambda .025 and t=4, classical error .04976, first correction .00974, second .00145. At .05, .06524 -> .02286 -> .00613. At .1, .06896 -> .03599 -> .01638. At .2, first correction improves the panel, but second-order grid result is resolution-sensitive; no claim of converged second-order accuracy.
- Joint holdout monitor accepts 5/16,7/16,10/16 at tolerances .01,.03,.1; zero observed false accepts. Individual monitor accepts 95/144,106/144,124/144, with 0,1,0 false accepts. This is a heuristic, not a bound. The 3% monitor has a false accept. No pooled independent binomial confidence interval.
- Measured-component replay is ~36x slower than lean wavefunction baseline on holdout. Low-dimensional wavefunction propagation is already efficient. The monitor is not a cost-saving controller in this implementation.

Receipts: results.json (all panels, jets, joint decisions, environment, timings), observables.csv, summary.csv, trajectory.csv, controller.csv, observable_controller.csv, audit.json, run.log, audit.log. Numeric outputs use double precision; elapsed times vary. No independent formal validation.
