# CERT-NUM-02 / CERT-DYN-01

Parent: CERT-NUM-01, MathCan PR #321, 1dc6a94014fad0a6e57aafb5adf9f194e9e16aba. That commit's hosted exact-reference and kernel replay jobs succeeded (47740960739). This tranche is a synthetic pilot with a separate formal layer; no native checkpoint, GPU, QPU or model API calls. No private source files copied.

## Reproduction

Node 22+: node reference.mjs | diff -u reference_receipt.json -
The receipt was executed with exact JavaScript BigInt rationals, not FloatLib. The checker consumes in-process canonical rational pairs; it does not claim hardened untrusted parsing. Matrices are bounded to dimension 16 in the checkers. The deterministic suite uses n=2..5; finite sample counts are not error-rate estimates.

## CERT-NUM-02

For square real A and candidate inverse B use the induced infinity norm. If eta=||I-BA||<1 then BA is invertible by the Neumann series. Finite-dimensional square factors are invertible. C=A^-1 gives C-B=(I-BA)C, and ||C||<=||C-B||+||B||. Hence ||C-B|| <= eta||B||/(1-eta). The code compares with exact Gauss-Jordan, verifies both inverse products and tests a near-singular example where the bound 1023 is attained. It rejects 128 paired invalid witnesses.

For symmetric H, certify H-lo I=L1 D1 L1^T and hi I-H=L2 D2 L2^T with exact reconstruction, unit-lower triangular L and positive diagonal D. For every nonzero z, L^T z is nonzero, giving positive quadratic forms. This yields a strict spectral interval (lo,hi). The 64 deliberately non-diagonally-dominant rank-one-plus-identity examples have certificates even when a positive Gershgorin lower bound fails; they are not representative random matrices. The construction makes both spectral endpoints known analytically, permitting independent review. The staged Lean theorem ldlt2 covers the 2D positivity identity only. General matrix/induced-norm instance and LDL bridge remain future work.

## CERT-DYN-01

For affine F(z)=Az+b, F^k(z)=Pz+v. With positive weights w, use ||z||_w=max_i |z_i|/w_i and ||P||_w=max_i sum_j |P_ij|w_j/w_i. A verified q<1 and ||F^k(c)-c||_w<=(1-q)R imply that the closed weighted ball maps into itself under F^k, and a unique fixed point of F^k lies in it. For an autonomous affine map, ||A^k||_w<1 globally also gives a unique fixed point of F, since F commutes with F^k. The code checks against the exact linear solve (I-A)^-1 b. The phase balls between visits may leave the certified ball. For a periodic sequence of different maps the same reasoning certifies a periodic orbit of the composed cycle, not necessarily an individual fixed point.

Nonlinear test family F(x,y)=(a y,b x+c x^3), with the selected nonnegative rational parameters. F^2(x,y)=(ab x+ac x^3,ab y+ca^3 y^3). On the infinity ball radius R, a sound Lipschitz bound is max(|ab|+3|ac|R^2,|ab|+3|ca^3|R^2), by factorization of the difference of cubes. Since F^2(0)=0, q<1 gives invariance, a unique fixed point of F^2 in that ball, and even-visit geometric error bounds. Odd visits have envelope |x|<=|a|R, |y|<=|b|R+|c|R^3. The 5,184 point checks independently evaluate the original composition and phase envelope. They do not establish the universal Lipschitz bound; the algebraic derivation and Lean statements do.

Explicit illustration F(x,y)=(2y,x/4+x^3/64), one-step expansion at (0,1), two-step Lipschitz factor 7/8 on [-1,1]^2. First visit may leave the square. The formal layer stages uniform real-domain cubic Lipschitz, two-step contraction/invariance and every-even-visit bound. The CI job compiles and replays the proof modules; use its actual logs for status.

## Next native gate

Import a hash-pinned public or otherwise authorized checkpoint into a local runner, with exact dyadic weight decoding and model semantics. Select a low-dimensional recurrent block and obtain *whole-region* derivative or algebraic bounds. Compare interval propagation over a whole cycle with weighted row-sum and exact composition. Certify intermediate phase envelopes and the residual of a candidate attractor. For discrete prediction claims, additionally prove a positive output margin on the entire certified set. Record model hash, source tensors, box, scales, mutation receipts, baseline parity, runtime and memory. A failed sufficient certificate is a valid result; do not call it instability. No local Jacobian sample or finite set of rollouts proves a region-level property.

Research arms: CPU only, 6 GiB hard process-tree/cgroup cap and 25 s per arm; dependency install/build budget is separate. The JavaScript connector runtime did not expose OS resource telemetry or permit imposing these limits; its execution is a finite reference only. Formal claims require kernel checking and audit of axioms. The root MathCan workspace is untouched.

## CERT-DYN-02: full quadratic metrics

For A=S^-1 R S/d with S=[[1,t],[0,1]] and R=[[u,v],[-v,u]], take P=S^T S. Exact multiplication gives A^T P A=((u²+v²)/d²)P. The 64 constructed systems have |A00|>=1, excluding every one-step positive diagonal weighted infinity certificate. Their quadratic certificates are exact, with strict q²<1. This does not exclude other norms or multistep row bounds. The 2D checker verifies SPD(P) and PSD(q²P-A^T P A) by exact principal minors, including zero pivots. It rejects 256 paired invalid witnesses and verifies 5184 finite energy identities. All 64 have q² <= (19/20)², so perturbations with P-norm <=1/20 preserve the P-unit ball by the triangle inequality. This models additive disturbances, not arbitrary changes to the operator or behavioral outcomes.

The Lean module CertLyapunov.lean stages the positive shear energy, exact general shear-rotation identity, 2D PSD implications, example orbit-energy identity and scalar disturbed-radius inequality. The finite checker and proof module have distinct scope.

## Native weight bridge

native_weight_probe.py is based on the public BPD loader at https://github.com/MoralityLabAI/BPD/blob/d93fb15ec5d9e87caefb5a7c8c983d982ef08e6c/mechinterp/loopscope02/scripts/trm_sudoku.py . It requires the actual SHA-256-pinned 7M TRM checkpoint, exact expected weight keys, and FP32 dyadic conversion matching the existing BPD loader. It tests the first 32 disjoint 2D principal blocks in each of two attention output projections. No adaptive coordinate selection. It solves P-A^T P A=I exactly and independently reconstructs the witness; a positive definite P and its row-sum upper bound imply a contraction. The experiment certifies standalone frozen principal blocks only. The complete transformer dynamics include attention, RMS normalization, nonlinear MLP and cross-coordinate couplings; those are outside the certified map. The local environment has no checkpoint or external network access (DNS failure). Hosted CI attempts the public checkpoint download, verifies its hash before loading, and runs a CPU-only single-process 6 GiB virtual-address cap and 25 s timeout, with dependency download time separately bounded. Native results require a successful executed receipt.

First hosted attempt 47743486089: rational replay succeeded; the normed-ring theorems elaborated, but ldlt2 failed due to a negation type mismatch. On 47743866239 the corrected matrix declarations elaborated with the standard foundational axioms; CertDynamics failed due to absolute-value syntax and noncomputable real definitions. Those were fixed on d56173d. The additional Lyapunov proofs and final combined kernel replay require a fresh hosted result.
