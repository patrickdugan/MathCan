# QFT / phase-space research

CPU-only investigation of semiclassical observable estimation for interacting oscillator chains, motivated by geometric quantum mechanics, Wigner–Moyal evolution and quantum-field mode representations.

## Experiment index

| Experiment | Scope | Recorded outcome |
|---|---|---|
| [IX-QFT-01](IX-QFT-01/README.md) | Classical and Wigner–Moyal controls | 9/9 numerical checks; quadratic Gaussian entanglement is compatible with classical phase-space evolution. |
| [IX-QFT-02](IX-QFT-02/README.md) | Perturbative Moyal corrections | Weak-coupling improvement; strong-coupling instability and a false accept in the observable-level controller. |
| [IX-QFT-03](IX-QFT-03/README.md) | Locality-restricted leading corrections | Radius-two local solver 27.59x faster than full leading-correction solver at 64 modes; spatial error grows at longer times. |
| [IX-QFT-04](IX-QFT-04/README.md) | Conditional rational locality bounds, adaptive controller, MPS references | Conditional insertion-tail bounds; empirical controller accepted 6/10 workloads, with one rejected audit timeout. |
| [IX-QFT-05](IX-QFT-05/README.md) | Self-consistent Gaussian control variates | Weak-coupling variance reduction; strong-coupling advancement fails. |
| [IX-QFT-06](IX-QFT-06/README.md) | Non-Gaussian response transport and integration by parts | Primary strong-coupling t=4 gate fails; exploratory t=8 improvement repeated on fresh scrambles and finer time steps. | 
| [IX-QFT-07](IX-QFT-07/README.md) | Covariance-weighted derivative partition | 57/57 receipt checks; primary twofold gate fails, transfer fails, late-time results inconsistent. |
| [IX-QFT-08](IX-QFT-08/README.md) | Training-free derivative balancing and time stratification | 90/90 checks; balanced derivatives fail all cases, fixed stratification has workload-specific short-time gains. |
| [IX-QFT-09](IX-QFT-09/README.md) | Variance-budgeted insertion-time allocation | 523/523 audit checks; twofold primary gate fails after fit costs, modest gains transfer to two larger-chain workloads. |
| [IX-QFT-10](IX-QFT-10/README.md) | Gaussian radial and time stratification | 25,356/25,356 receipt and sampler checks; crossed-strata primary gate fails; coordinate change alone merits a follow-up. |
| [IX-QFT-11](IX-QFT-11/README.md) | Gaussian coordinate transport and rare-response audit | 7,965/7,965 checks; all radial arms fail primary gate; large late-time reference remains noisy. |
| [IX-QFT-12](IX-QFT-12/README.md) | Conditional insertion-time quadrature | 5,968/5,968 checks; all five rules fail the joint bias/efficiency gate; 32 nodes alone pass the bias screen across workloads. |
| [IX-QFT-13](IX-QFT-13/README.md) | Unbiased conditional insertion-time control variates | 6,471/6,471 checks; all five candidates fail the efficiency gate; mirror pairing has the strongest worst-cohort result. |
| [IX-QFT-14](IX-QFT-14/README.md) | Variance-aware antithetic matching | 2,967/2,967 checks; learned matching fails charged and inference-only advancement gates. |
| [IX-QFT-15](IX-QFT-15/README.md) | Exact backward observable-jet transport | 1,765/1,765 audit checks; 5.24x and 4.50x speedup at three and five modes; primary speed gate fails as cubic tensor cost grows. |
| [IX-QFT-16](IX-QFT-16/README.md) | Locality-restricted backward transport | 5,350/5,350 checks; all primary gates fail; 33-mode short-time nine-mode window achieves 3.93–4.00x speedup at .001015 maximum root error. |
| [IX-QFT-17](IX-QFT-17/README.md) | Exterior-forced backward transport | 7,408/7,408 checks; seven-mode solver passes primary gate and fresh late-time challenge, 2.94–8.32x pilot cohort speedup at maximum .002861 root error. |
| [IX-QFT-18](IX-QFT-18/README.md) | End-to-end variance efficiency | 8,655/8,655 checks; primary and matched-budget efficiency gates fail; expanded audit finds seven-mode root error above .005. |
| [IX-QFT-19](IX-QFT-19/README.md) | Unbiased sparse spatial control variates | 19,605 audit/replay checks; charged gate fails for both windows; residual variance is tiny but efficiency is cohort-sensitive. |
| [IX-QFT-20](IX-QFT-20/README.md) | Asymmetric Sobol allocation | 33,628 audit/replay checks; all primary gates fail; 65-mode five-site/four-residual candidate retains positive charged gains in fresh cohorts. |

The original experiment bundles are byte-preserved in `archives/`. IX-QFT-01 through IX-QFT-18 have 272 expanded experiment files. IX-QFT-19 has browsable source, summaries and a byte-preserved eight-part ZIP with `IX-QFT-19/restore.py` for verified reconstruction of the original archive and raw receipts. IX-QFT-20 has browsable source, summaries and a byte-preserved four-part ZIP with `IX-QFT-20/restore.py` for verified reconstruction. The first archive's original `phase_space_gym/` directory is normalized to `IX-QFT-01/`. Verify with `cd archives && sha256sum -c SHA256SUMS`. Their READMEs describe each model, sampling and reference setup, measured results, and reproduction procedure.

## Research status

These experiments are numerical research pilots. They do not establish quantum simulation complexity, rigorous total quantum-observable error bounds, a general-purpose efficient classical quantum simulator, or a formal Lean theorem. Distinguish leading-correction error, spatial truncation, sampling, numerical discretization, and perturbative remainder. Preserve negative results and archived receipts. No GPU or QPU was used for IX-QFT-01 through IX-QFT-20.

## Next research direction

IX-QFT-20 rejects general advancement of asymmetric Sobol spatial correction. Next, freeze the five-site/four-residual candidate and run a scale-specific experiment on 33, 65, 129 and 257 modes, with independent cohorts, exact charged-cost controls, same-root full-chain comparisons and residual-tail audits. Preserve negative primary gates and the exploratory selection of confirmation arms.

Background reading: Paul Teller, *An Interpretive Introduction to Quantum Field Theory*; phase-space evolution and semiclassical nonlinear-response methods.
