# TENSOR-CRYPT-01: Exact gauge simulation and leakage barriers

Date: 2026-12-01. Research prototype; synthetic finite-field examples only. Not a cryptographic primitive, a concrete work-factor estimate, or a proof of FHE/obfuscation security.

## Motivation

- Vitalik Buterin, [Some non-consensus optimistic predictions on the future of FHE (and obfuscation) given recent lattice news](https://ethresear.ch/t/some-non-consensus-optimistic-predictions-on-the-future-of-fhe-and-obfuscation-given-recent-lattice-news/26316), 2026-12-01: batched hiding inside large objects with width-based security.
- Gentry and Jutla, [Obfuscation using Tensor Products](https://eccc.weizmann.ac.il/report/2018/149/), 2018: algebraic obfuscation, restricted attack models and a one-more masked tensor problem. Our toy models are distinct; no reproduction of that scheme or its security argument is claimed.
- OpenAI, [November 24 arithmetic complexity manuscripts](https://github.com/openai/math/blob/main/history.md#november-24-2026): new arithmetic lower bounds. No cryptographic reduction from these results is established here.

## THEOREM A: Exact full-vector oracle simulation

Let A[i,b] be d-by-d matrices over a finite field F_q, for layers i=1,...,L and branches b=0,...,k_i-1. Reference matrices A[i,0] are invertible; other branches may be singular. Publish B[i,b]=S_i A[i,b] S_(i-1)^(-1), with independent uniform GL_d masks internally and S_0=S_L=I. The oracle returns the complete vector A[L,b_L] ... A[1,b_1] x for arbitrary x and branch word. Public shape, field and dimensions are fixed; no extra metadata or mask side channels are included.

Define P_0=I and P_i=A[i,0]P_(i-1). Let T_0=P_L and T_(i,b) be the matrix for the reference word with branch b substituted at layer i. Recover these matrices using d standard-basis queries per word. Set C[i,b]=T_0^(-1)T_(i,b) for i<L and C[L,b]=T_(L,b). For i<L this equals P_i^(-1)A[i,b]P_(i-1), and the endpoint case is A[L,b]P_(L-1). Thus C is obtained by internal gauge change D_i=P_i^(-1), D_0=D_L=I. Fresh uniform R_i remask C. Coupling R_i=S_i P_i at internal positions (and identity endpoints) yields exactly B. Multiplication by fixed P_i preserves uniform measure and independence. Therefore the entire public transcript has an exact simulator from the vector oracle. Cost: d*(1+sum_i(k_i-1)) vector queries and polynomial field work.

This theorem is an ordinary algebraic argument, not a Lean-kernel-checked result. It is information-theoretic relative to the explicit oracle and transcript. It does not give general obfuscation, public-key encryption or a secret scalar-output function.

### THEOREM B: reconstruction query lower bound

Write m=sum_i(k_i-1). Distinct behaviors in this class are in bijection with canonical parameters T_0 in GL_d(F_q) and m arbitrary d-by-d matrices C[i,b] (b>0). Reference C[i,0]=I for i<L and C[L,0]=T_0. The baseline and single-deviation words uniquely recover all canonical parameters. Hence there are |GL_d(F_q)| q^(m*d^2) distinct functions. An exact deterministic reconstruction algorithm making Q adaptive full-vector queries has at most q^(d*Q) possible response transcripts. Consequently Q >= ceil((log_q |GL_d(F_q)|+m*d^2)/d). This is a query-model lower bound; it provides no lower bound on extraction from explicit public matrices. For d>=2 it matches the basis-query upper bound, since |GL_d(F_q)|=q^(d^2) product_(j=1)^d (1-q^(-j)), and the product is greater than q^(-d). For q=2 use product_(j=2)^d(1-2^(-j)) >= 1-sum_(j=2)^d 2^(-j)>1/2; for q>=3 use the analogous union bound. The exceptional d=1,q=2 baseline is fixed and needs no query.

## THEOREM C: Leakage outside the theorem's interface

Over F_2, two programs have two layers. In both, all reference matrices and all second-layer branches are I. The first-layer nonreference matrix is diag(1,0) in program A and I in program B. Project the final output onto the first coordinate. Every branch word and input has identical projected output in the two programs. Yet rank of the first-layer nonreference masked matrix is 1 versus 2 for every mask; the transcript distributions have disjoint support. If a simulator depended only on the projected oracle, it would have the same output distribution for both programs, contradiction.

Second control: in both programs all second-layer branches are zero. First-layer matrices are all diag(1,0) in A and I in B. Full-vector outputs agree (all zero), but the first-layer rank distinguishes them. The reference invertibility assumption is essential to theorem A as stated.

## THEOREM D: Reversible padding removes one rank leak and preserves pencil rank

For arbitrary square A, define L(A)=[[A,I],[I,0]]. It is invertible with inverse [[0,I],[I,-A]], checked by block multiplication. Applied to (x,0) it yields (Ax,x). This is a one-step lift; a multi-step implementation must specify retained ancillas and their allowed observations.

For distinct same-layer instructions A,B, L(A)-L(B)=[[A-B,0],[0,0]], so rank(L(A)-L(B))=rank(A-B). With shared left/right invertible masks S,T the rank of S(L(A)-L(B))T^(-1) is unchanged. Consequently equal individual instruction ranks fail to eliminate joint leakage. In particular the first-layer projected control above remains distinguishable after lifting each branch, since the difference from the reference has rank 1 versus 0. For a one-layer version with ancilla initially zero and only the first output coordinate released, the two lifted programs have identical observable output. This counterexample is specific to shared gauges and this padding map.

More generally for arbitrary coefficients lambda, a family of same-layer transitions B_j=S A_j T^(-1) reveals the rank function lambda -> rank(sum_j lambda_j A_j). With locally separable tensor masks, flattening ranks may also survive. These are candidate invariants for future negative controls, not a universal attack.

## CHECKED receipts

Run with a Node-compatible JavaScript engine:
    node research/tensor_crypt/verify.js
    node research/tensor_crypt/padding_control.js

The scripts' function bodies were executed in a sandbox JavaScript runtime before commit. The stored receipts give deterministic counts; CI and a separate Node execution are still pending. No external dependencies; finite-field matrices use exact small integer arithmetic with modular reduction. The seed in verify.js is for reproducibility only, never cryptographic randomness.

- 64 sampled programs over F_2,F_3,F_5,F_7; 2,688 complete path equality checks; 1,224 oracle calls; 64 gauge couplings; 576 individual branch-rank checks.
- Enumerated all 36 pairs of internal masks in GL_2(F_2), comparing exact empirical frequency maps over all possible masks (36 distinct transcripts in each distribution, exactly equal).
- Both projection and singular-reference controls agree on all 16 word/input pairs, while rank separates their public views for all six internal masks.
- All 97 2-by-2 matrices over F_2 and F_3 pass two-sided padding inversion; all 6,817 ordered matrix pairs pass the pencil-rank identity and masked-pencil checks.

## Gym contract (proposed)

1. TC-01A: reproduce simulation and leakage controls; derive the proof and exact query bounds independently.
2. TC-01B: prove and test equal-rank padding and matrix-pencil leakage. Generate pairs with identical public behavior and matched individual rank, pencil rank, then higher invariants; retain witnesses that truly match the declared constraints.
3. TC-02: model tensor-local versus global gauges; test flattening ranks, short contraction invariants and observable quotient dimensions. Separate white-box and permitted oracle access. Include dense global gauges as controls and measure representation cost.
4. TC-03: freeze an explicit masked tensor distribution, leakage predicate, attack budget, field and observation model. Implement low-degree and contraction-only adversaries; include exhaustive small-instance certificates and train/test generator-family splits. Attack failures are finite evidence only.
5. TC-04: study the exact statements of the 2018 one-more masked tensor problem and 2026 tensor geometry results. A transfer theorem needs an explicit reduction: if a permitted extractor of cost s yields an arithmetic circuit for a known hard polynomial with cost at most g(s,n), then the lower bound on the polynomial constrains s only in that model. Account for sampling, advice, divisions, degree, success probability, and overhead. No such reduction has been found here.
6. TC-05: define batch-size/width experiment using verified correctness, adversarial distinguishing advantage, actual memory, preprocessing, online time, and amortized per-lane cost. Test padding and compression shortcuts. Only discuss quantum security if the exact access and resource model supports it.

Every candidate report must include: threat model, allowed interface, instance distribution, correctness witness, attack transcript, explicit invariants, failed hypotheses, seeds, resource accounting, and a claim ledger separating theorem, finite check, conjecture, and blocked proof. Use held-out generator families, not just held-out seeds. Do not score an attack as defeated merely because it times out. No deployment, real-key use or assurance claims.

## Open blockers

No Lean file yet; local kernel verification and proof dependency audit remain open. No actual masked tensor construction, obfuscation experiment, average-case reduction, or unrestricted classical/quantum lower bound. Formalize theorem A and D first; then extend beyond matrix gauge controls.

## Continuation results

- [TC-02 / TC-03: tensor orbit and pencil hierarchy](TENSOR_LOCAL.md).
- [TC-04: global-mask commutants and exact posterior ambiguity](BATCH_COMMUTANT.md).
