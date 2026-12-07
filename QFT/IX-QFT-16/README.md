# IX-QFT-16: Locality-restricted backward transport

CPU-only frozen development pilot following MathCan `a4ee79c7d8d5c9b1d415633a9ff14c4a9b2bd4fc`. Target: the complete 128-midpoint finite-step (dt=1/64) conditional leading-Moyal integral, with five central insertion sites, seven normalized observables, and the full open-chain Hamiltonian as reference. The window is centered, open at its boundaries, initialized by cropping the same full Gaussian root. All five insertion sites retained. The backward jet kernel is inherited unchanged; the forward comparator shares the same trajectory across insertion nodes. All four inherited primary workloads and two larger scaling controls, two cohorts of four independent Sobol scrambles with four roots each; 32 paired roots per workload. Sobol roots within each scramble are dependent. Timing rotates arm order and includes sampling, cropping, path, jet transport and integration. JIT warmup excluded from panel timing. Protocol and run source frozen before main run, not external preregistration.

## Outcome

All nine fixed/adaptive arms fail the combined primary gate (>=2x median paired speedup in every primary cohort and <=.005 maximum absolute difference across root-level integral means and observables in every primary panel). The dense backward nine-mode window is 3.997/3.934x faster than full forward on the 33-mode t=4 scaling control; its maximum observed root error is .00101524. Its same-window forward comparator is 2.703/2.643x faster than full forward, so part of the speedup comes from spatial truncation. The 13-mode t=4 primary has a nine-mode backward error .00081644 and ratios 2.067/1.878x; narrowly fails the second cohort speed gate. At t=8, the 13-mode window on N=17 and N=65 has errors .01013365 and .00924571, exceeding the root-level screen despite smaller errors of the panel means. The 9-mode t=4 full exact backward comparison has ratios 1.519/1.495x and numerical error <=3e-15 on the root integrals. 

| N, lambda, t | Nine-mode backward speedup A/B | Max root error | 13-mode backward speedup A/B | Max root error |
|---|---:|---:|---:|---:|
|9,.20,4|1.520/1.502|3.0e-15|1.519/1.495|3.0e-15|
|13,.20,8|1.948/1.861|.120840|.643/.638|1.2e-14|
|13,.15,4|2.067/1.878|.000816|.704/.680|2.7e-15|
|17,.15,8|2.425/2.445|.089818|.824/.841|.010134|
|33,.15,4|3.997/3.934|.001015|1.435/1.475|1.768e-6|
|65,.15,8|4.029/4.111|.044426|1.463/1.551|.009246|

All J=.4. Windows larger than the chain are clipped. Full per-arm results and per-root means in the raw receipt and summary CSV. The largest root error over the five-mode windows is 1.808419 (strong t=8), illustrating the difference between small-window numerical equivalence and truncating the Hamiltonian. The same-window comparison passes every numerical gate, including 688,128 archived pointwise comparisons: max scaled discrepancy 1.21236e-13, max root-integral numerical difference 2.84217e-14. The independent fresh endpoints/sparse-node test adds 1,680 comparisons, and uncoupled full-versus-window and harmonic-zero checks pass. Pointwise scaled error is |candidate-ref|/max(1,|ref|). Archive contains per-observable and panel maxima, not full node arrays.

## Adaptive rule

Start with radius two; enlarge through 3,4,6 until maximum absolute change in the seven root-level integrals over all four roots is <=.0025. Return the larger window. At full chain or exhaustion, run full forward; all earlier window evaluations charged. No full-chain truth available to selection. All 48 adaptive panels pass the observed .005 root-level screen, with 13 window acceptances and 35 exact/fallback evaluations. For N=9 and N=13 strong t=8 all panels reach the full chain; on N=17 and N=65 all panels exhaust the radius ladder and fall back. On N=13 weak t=4, five of eight stop at nine modes; on N=33 t=4, five stop at nine and three at thirteen modes. Adaptive paired speedups A/B: .679/.671, .523/.528, 1.152/.816, .348/.351, 1.653/2.433, .489/.494. This is an empirical convergence screen, not a bound. Panel maxima can hide cancellation; the strict gate is root-level. The pilot's sample budget is small and cannot establish uniform or probabilistic tail coverage. No new quantum reference or formal locality bound.

## Reproduce

From MathCan/QFT with IX-QFT-06, IX-QFT-12 and IX-QFT-15 present:

```sh
cd IX-QFT-16
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python run.py
# On a successful rerun, record exit code 0 in receipts/exit and rerun verify.py.
```

The archived raw JSON is losslessly gzip-compressed; the verifier uses the original compressed receipt unless a new raw JSON is present. Source pins, protocol hashes, all summary and adaptation choices, pointwise error maxima, fresh uncoupled/harmonic and endpoint controls replayed: 5350 checks. 48 panels, 488 timed arms (adaptive arms may evaluate multiple windows), 40.153 seconds benchmark elapsed including 8.802 seconds warmup, peak RSS 328132 KiB (320.4 MiB). No GPU/QPU. Runtime is host-specific. The verifier replays numerical claims and checks fresh controls; it does not rerun all archived panels. No Lean proof or hosted CI claimed. A shell streaming launch was unsupported before source creation; the subsequent local subprocess completed successfully. Compression and verifier support were added after the run, with verification repeated on the compressed receipt.

## Follow-up: exterior forcing with frozen derivative boundaries

Avoid truncating the classical trajectory. Propagate the full classical path once, then pull back the terminal-coordinate jets in a restricted window using the true position-dependent coefficients at each step. The exterior supplies the boundary force along the base path, while derivatives through exterior coordinates are omitted. This separates base-path error from derivative leakage. Compare frozen-path local backward with cropped open windows and full forward, paying for the full classical path. A local-versus-full response difference is still an empirical diagnostic. Explore larger forward windows and hybrid radius/algorithm selection, and assess whether rigorous tail estimates could support a cheap conservative screen. No follow-up result claimed yet.
