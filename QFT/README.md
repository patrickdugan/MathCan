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

The original experiment bundles are byte-preserved in `archives/`. All 115 original files are also expanded under the numbered experiment directories, with Git subtree hashes independently checked against a local extraction. The first archive's original `phase_space_gym/` directory is normalized to `IX-QFT-01/`. Verify with `cd archives && sha256sum -c SHA256SUMS`. Their READMEs describe each model, sampling and reference setup, measured results, and reproduction procedure.

## Research status

These experiments are numerical research pilots. They do not establish quantum simulation complexity, rigorous total quantum-observable error bounds, a general-purpose efficient classical quantum simulator, or a formal Lean theorem. Distinguish leading-correction error, spatial truncation, sampling, numerical discretization, and perturbative remainder. Preserve negative results and archived receipts. No GPU or QPU was used for IX-QFT-01 through IX-QFT-06.

## Next: IX-QFT-07

Proposed: time-bin and observable-specific, independently fitted covariance-weighted mixtures of the four integration-by-parts representations; weights sum to one. Compare against forward derivatives and the frozen discrete derivative-transfer policy, charging policy fitting as well as evaluation. Test the primary t=4 strong-coupling regime, late-time t=8, and fresh regimes. This is a proposal, not a completed result.

Background reading: Paul Teller, *An Interpretive Introduction to Quantum Field Theory*; phase-space evolution and semiclassical nonlinear-response methods.
