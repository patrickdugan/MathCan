# LWE-ALG-01 — Structured Symbolic Rank

Scope: mathematical rank inequalities and counterexamples on abstract finite-field polynomial spaces. No secret recovery implementation, real keys, or security-level estimates.

## Results

A. General alphabet: for prime q, 2 <= r < q and D > r, use R=F_q[x]/(x_i^q). The generic rank of lambda -> (Q -> lambda(L^r Q)) on W <= R_D^* is at least (dim(W)/(r+1))^(1-r/D). Extend the equivariant Borel specialization in Kothari et al. §4.4 to degree r. For the resulting triangular-invariant family, write A_j for the x_1-exponent-j layer. The shadow inclusion follows by the shear coefficient -(j+1), which is nonzero for j+1 <= r < q. Put a=sum_{j>=r}|A_j|. Iterated multiset shadows imply |A_j| <= a^((D-j)/(D-r)) for j<r, and h <= (r+1)a^(D/(D-r)). This is a written proof extension; external review and full Lean formalization remain open.

B. Exact small-case validation: 225 inequalities over 83 nonempty shifted families. Integer-power comparisons avoid floating-point rounding.

C. CRT obstruction: in a split ring, a shift scales a form on the nu-th eigenspace by zeta_nu^j. Degree-r contractions on a pure-component residual space scale by zeta_nu^(jr), preserving their kernels. If W is the direct sum of pure-component residual spaces and D>r, the single-row outputs lie in disjoint monomial subspaces. The stacked block therefore has exactly the same rank as one row. This remains true with all components occupied.

D. Full-support counterexample: q=17, eight roots of X^8+1, two variables per component, degree four, cubic contraction. Occupied components 1,2,4,8 have dimensions 5,10,20,40, and rank 2,4,8,16 for both one row and all eight shifts. Three distinct abstract directions reach 5,10,20,40. 2304 nonzero direction/root combinations checked.

E. Next mathematical question: what mixed-component information is sufficient to rule out this obstruction? Support cardinality alone fails. Any proposed strengthening must survive the direct-sum control, changes of basis inside each component, and mixed-character collision counterexamples. No deployment-specific claims follow.

F. Formalization: MathCan/LWEALG01.lean contains a small pointwise kernel-scaling lemma, not the general rank theorem. The Lean executable was unavailable in the execution environment; compiler validation is pending.

## Reproduction

Run `node research/lwe_alg01/audit.mjs`. The expected receipt is recorded below. Tests are deterministic and use bounded abstract polynomial spaces.

- 31, 45, 7 nonempty shifted families; 62, 135, 28 exact inequality checks.
- 2304 nonzero direction/root cases.
- CRT roots mod 17: 3,5,6,7,10,11,12,14.
- Four direct-sum support controls as above.

## References

- Kothari, Metger, O'Donnell, Shutty, Wu, https://arxiv.org/abs/2609.40321, §4.4.
- Lin and Vasudevan, https://eprint.iacr.org/2026/2426.
- Youmans, https://eprint.iacr.org/2026/2420.

The latter two works establish different algorithmic results under their own parameter hypotheses. This campaign concerns the mathematical limits of a specific rank argument.
