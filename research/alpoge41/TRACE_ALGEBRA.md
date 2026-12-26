# ALPOGE-41: Newton-basis scaled differences and dominance blocks

## Mathematical representation

For a list c of integer coefficients define P(n) = sum_j c_j choose(n,j). TraceAlgebra.lean defines the Pascal basis and this polynomial directly using Std. The lists may be padded with zero coefficients: their lengths are syntactic multiplicity bounds, rather than necessarily the minimal characteristic multiplicities.

Pascal's rule gives P(n+1)=P(n)+P_tail(n). For a term b^n P(n), applying the scaled difference f(n+1)-B*f(n) gives b^n[(b-B)P(n)+b*P_tail(n)]. If b=B, the new coefficient list is b times the original tail; a nonempty list loses exactly one entry. Otherwise the list is obtained by mixing each coefficient with its successor (zero when absent), preserving length. On any lane, the sum of coefficient-list lengths cannot increase, and decreases strictly whenever a selected base occurs with a nonempty list. Zero-length terms may be retained. These facts suffice for termination of a reference recursive representation.

The existing Python and JavaScript solvers use ascending monomial coefficients. The reference replay converts these to Newton coefficients using successive differences of P(0),...,P(d), and tests the identity against direct monomial evaluation. The general monomial-to-Newton conversion theorem and adapter are not proved in Lean here. The Pascal recursion is reference semantics, not a recommended evaluator at enormous indices. Duplicate-base grouping and parity-lane equivalence remain separate obligations.

## Dominance block

For natural b,g,t the integer Bernoulli inequality is

    b^t * (b+t*g) <= b*(b+g)^t.

Induction on t follows by multiplying the previous inequality and using the extra nonnegative term t*g^2. When b>0 and b<=t*g, cancel b to obtain 2*b^t <= (b+g)^t. This is the block-doubling bound behind the existing certificate, with B=b+g and t=ceil(b/g) when g>0.

For any B>=b and a valid doubling block, induction on m yields

    2^m*b^(t*m+r) <= B^(t*m+r)

for every nonnegative remainder r (no upper bound on r needed for this inequality). Given k>0, b>0, a strict scalar threshold 2*S*k^e < L*2^m, and the preceding ratio bound at k, envelope_dominance derives

    2*S*k^(d+e)*b^k < L*k^d*B^k.

This is the comparison needed between the leading polynomial-exponential term and the lower-base coefficient envelopes. The new module does not yet prove the coefficient envelopes themselves or persistence of the scalar threshold at every later index. Those premises must be discharged before claiming a complete formal dominance certificate.

## Replay and kernel status

The independent JavaScript BigInt replay was executed before committing. It checked:
- 781 monomial-to-Newton conversions, 6,248 direct polynomial value comparisons, including an index 10^40+37.
- 11,715 scaled-difference cases, 93,720 coefficient-value comparisons, 2,340 selected-base length drops, and 9,372 preserved other-base lengths.
- 186 actual signed exponential lanes and 2,418 direct sequence identity comparisons.
- 1,183 Bernoulli cases, 723 admitted doubling blocks, 14,460 block-remainder checks, and 12,288 strict envelope comparisons.
- Four explicit negative controls.

The deterministic replay is independent of the Lean kernel. Run from research/alpoge41:

    node algebra_replay.mjs > /tmp/algebra.json
    diff -u algebra_receipt.json /tmp/algebra.json

TraceAlgebra.lean contains 18 general theorem declarations and five concrete fixtures. It has no sorry or custom axiom declarations. Local Lean and Lake are unavailable. The hosted workflow checks all 23 axiom reports against the standard allowlist; new kernel verification was queued at initial inspection. Previous head 3d5e64c59667b80515b13aa0fc1239dfc67a815a passed all three hosted workflows (48251900526, 48251909698, 48251909786). Root and applicable research AGENTS.md lookups returned 404; root Lean project unchanged.

## Next gate

Prove coefficient envelopes and persistence of the dyadic threshold, then connect the actual monomial inputs and signed interval sums to the recursive certificate calculus. Keep this reference Newton representation separate until its adapter has a checked equivalence theorem. No model training, confirmation access or new frontier proof. Local archive retrieval remains blocked by DNS; original source audit remains 0/41.
