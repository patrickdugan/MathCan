# IX-QFT-17: Exterior-forced backward transport

CPU-only development pilot following MathCan `58304b9d7a4552c2183928c5abf64d6ed843eead`. Target: the complete 128-node finite-step (dt=1/64) conditional first Moyal correction, five central insertion sites, seven observables, full open-chain Hamiltonian. This is a finite-map semiclassical target, not a continuous-time or full quantum accuracy claim.

## Method

For a centered window W and its complement E, compute the full Verlet trajectory once. For each local kick, prescribe the exterior position values from that trajectory at the corresponding step. The local force is F_W(x_W,x_E(k)) = -x_W-lambda*x_W^3-J*adj_W*x_W-J*boundary*x_E(k). The last term is independent of the local perturbations. Thus the local first derivative is the inherited tridiagonal force Jacobian evaluated on the true path, and higher derivatives are the inherited diagonal -6 lambda x and -6 lambda. The full trajectory restricted to W solves this time-dependent forced local map with the original local initial data. In the suffix map at each aligned insertion time, vary only the chosen local momentum and freeze the exterior histories. Inherited backward pullbacks through the local shears then compute its third derivative exactly up to floating-point error. Terminal local momentum and position are taken from the full trajectory. No derivative through the prescribed exterior is included, so this is approximate for the full map except when W is the entire chain or exterior coupling vanishes.

For identical roots, `Q_crop - Q_full = (Q_crop - Q_forced) + (Q_forced - Q_full)` componentwise. The first difference changes base path at fixed derivative window; the second measures omitted derivative propagation. Absolute maxima do not add or furnish a bound. Forced and cropped arms use the same radius and algorithm: backward for widths <=9, forward for larger widths. Full comparator uses the inherited full-chain shared-path forward kernel. The full base path is charged in each forced arm; adaptive arm reuses it, charges all attempted windows, and uses a full forward fallback if required. All arms include sampling, derivatives and reductions. Common warmup excluded from panel times.

## Frozen pilot outcome

**ADVANCE_FIXED_FORCE3 (empirical development gate).** The seven-mode exterior-forced window alone passes all four primary cases: >=2x median paired speedup in both independent cohorts and <=.005 maximum absolute root-integral error across all seven observables. Both larger scaling controls also pass those thresholds. Per workload: two cohorts, four independent scrambled Sobol panels per cohort, four matched roots per panel (32 roots). All J=.4. Roots within a scramble are dependent. The seven-mode window preserves all five insertion sites.

| N,lambda,t | Force 7 speedup A/B | Cropped 7 max root error | Forced 7 max root error |
|---|---:|---:|---:|
|9,.2,4|2.938/2.958|.009372903|6.08668e-7|
|13,.2,8|4.065/4.019|1.4873437|.002861212|
|13,.15,4|3.765/3.725|.003352983|8.94679e-7|
|17,.15,8|4.917/4.675|.1086986|.002268903|
|33,.15,4|7.822/8.103|.008993771|2.88668e-7|
|65,.15,8|8.319/8.266|.22972364|.001856046|

Five-mode forced windows fail the long-time error gate (.019–.044 observed maxima); nine-mode windows have much smaller errors but miss the speed gate on the 9-mode primary. The largest seven-mode cropped/forced error ratio is not itself a certificate; at N=13,lambda=.2,t=8 the ratio is about 520. Maximum cohort median full-path fraction of forced seven-mode elapsed is 2.51%. The adaptive arm (successive radii 3,4,6,8 with .0025 comparison screen) returns 38 screen acceptances and 10 exact full-chain results, zero observed .005 root-level violations. It fails the speed gate on the primary cases. The larger 65-mode adaptive control achieves 2.950/3.064x with maximum root error 6.631e-5. Complete per-arm timing and error data, path fractions, root means and adaptation decisions in `receipts/run.json.gz` and `receipts/summary.csv`. These finite samples do not establish coverage for rare initial states or uniform bounds.

## Fresh late-time confirmation

Post-pilot challenge chosen after viewing the results: fixed seven- and nine-mode forced windows, same full comparator, two fresh cohorts of four independently scrambled panels with eight roots each per workload (64 new roots, double the pilot per-case count). `confirm.py` hashed before execution. Same dt and 128 nodes, no fitting. All three seven-mode challenges pass the 2x/.005 gate.

| N,lambda,t | 7 speedup A/B | 7 max error | 9 speedup A/B | 9 max error |
|---|---:|---:|---:|---:|
|13,.2,8|3.885/3.868|.002503112|1.913/1.940|6.46972e-5|
|17,.15,8|4.821/4.846|.002486981|2.445/2.487|7.38878e-5|
|65,.15,8|8.388/8.060|.002240903|4.207/4.429|4.53974e-5|

These confirmations use new seeds distinct from all main panels. They challenge only the selected late-time workloads, not a new independent broad preregistered test. Seven-mode speed and error thresholds are descriptive empirical advancement criteria.

## Verification

Main checker passes 6,921 checks, confirmation receipt checker 487 (7,408 total). Main audit independently replays all summary metrics, seed separation, signed root-error decomposition, adaptive decisions and gate outcomes. Fresh sparse-node forced backward/forward checks (2,016 pointwise observable comparisons) have max scaled difference 1.166e-14 and max absolute difference 3.864e-14. Full-window forward matches the inherited reference exactly; uncoupled crop/force control max error 1.954e-14; harmonic correction zero. Independent explicit boundary-forced Verlet replay agrees with the local base path and terminal momenta to 6.44e-15. A 55-digit mpmath differentiation audit of 24 third derivatives of terminal position and momentum, at four insertion nodes and three sites, agrees to 4.58e-16. The audit compares the local forced map, not the exact full-chain perturbed trajectory. The confirmation checker initially imported the identically named inherited verifier; corrected by loading this experiment's verifier explicitly, and the successful replay passed. The initial streaming launch was unsupported; the subsequent subprocess completed. No new Lean result or external CI status claimed by local receipts.

## Reproduction

From MathCan/QFT with IX-QFT-06, IX-QFT-15 and IX-QFT-16 present:

```sh
cd IX-QFT-17
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify_confirm.py
# To regenerate (machine timings and resulting receipt hashes will differ):
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python run.py
# record successful exit code 0 in receipts/exit
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python confirm.py
# record successful exit code 0 in receipts/confirm.exit
```

Python with NumPy, SciPy, Numba and mpmath. Source pins in `run.py`; frozen protocol/source hashes in `frozen.sha256` and `confirm.sha256`. Main 48 panels / 576 timed arms / 192 distinct matched roots; confirmation 24 panels / 72 timed arms / 192 matched roots. Main elapsed 32.76 s (5.56 s common warmup), confirmation 10.13 s (.28 s warmup); max recorded RSS 304280 KiB (297.1 MiB); verification separately run. No GPU/QPU. Machine-dependent timings. Archive stores full root-integral means and pointwise maxima, not complete node-level arrays. Replay checks archived receipt consistency plus fresh controls, rather than independently rerunning every timing panel.

## Follow-up IX-QFT-18

Return to the original variance-per-CPU-cost question, now that complete conditional time integration is cheaper. Compare exterior-forced seven/nine-mode all-node backward sweeps against full-chain joint sampling and mirror pairing, charging full paths and all derivative work at matched elapsed budgets. Use independent high-sample finite-map full-forward references and paired root-error diagnostics, with a separate spatial bias screen. On fixed full paths, frozen exterior introduces a potentially systematic spatial error. Estimate this separately from between-scramble variance; do not use a variance-only success gate. A full-integral speedup does not imply a speedup versus single-node sampling or a rigorous quantum simulation guarantee. No IX-QFT-18 result claimed here.
