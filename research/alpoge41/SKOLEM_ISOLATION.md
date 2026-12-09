# ALPOGE-41: recursive sign isolation

## Domain and proof

For a finite sum of integer polynomials times powers of nonzero signed integer bases, use the parity grouping in skolem_dominance.py to obtain two lanes f(k)=sum_i P_i(k)b_i^k with distinct positive integer bases and nonzero normalized polynomials. The existing dominance certificate supplies a finite index N and a constant sign thereafter. A zero lane has N=0 and sign zero.

Define total multiplicity M=sum_i (deg P_i+1). On a nonempty lane choose its largest base B and define Df(k)=f(k+1)-B*f(k). The new polynomial on b_i is b_i P_i(X+1)-B P_i(X). At b_i=B its degree decreases by one, with a constant disappearing. At every other base its leading coefficient is multiplied by the nonzero integer b_i-B, so the degree is unchanged. Hence M decreases exactly by one. The empty lane terminates the recursion.

Since B>0,

    f(k+1)/B^(k+1) - f(k)/B^k = Df(k)/B^(k+1),

the exact sign partition of Df on an integer interval [a,b] determines strict increase, constancy, or strict decrease of f(k)/B^k on its vertices [a,b+1]. The sign of f is the sign of this normalized sequence. Recursively partition the differences. On each strict monotone piece, two binary searches locate the first nonnegative and first positive value of the direction-adjusted normalized sequence. This gives its negative, zero and positive runs, including an empty run when there is no crossing. Constant pieces require one sign query. Adjacent vertex pieces share an endpoint, which is assigned only to the earlier piece. Merge adjacent equal signs. A singleton is evaluated directly. A certified tail can truncate the required interval at each recursion level.

Induction on M proves soundness of the returned partition if all sign comparisons succeed. Exact integer evaluation without an imposed budget would terminate on this finite problem. The implementation is resource-capped and may abstain. Nothing here establishes a new decidability result for general Skolem or general algebraic roots, nor a polynomial-time bit-complexity result.

## Certified sign comparisons

If all nonzero term coefficients P_i(k) have the same sign, it is immediate. Otherwise a conservative bit-length bound admits exact unscaled integer evaluation when affordable. For larger indices divide by the largest active positive exponential base B^k. Let S=2^w and enclose S*(b_i/B)^k by integer endpoints.

Initialize a ratio enclosure with floor(S*b_i/B), ceil(S*b_i/B). For positive interval endpoints [l,u]/S and [L,U]/S, their product is enclosed by [floor(l*L/S),ceil(u*U/S)]/S. Binary exponentiation preserves enclosure by induction; the unit ratio is represented exactly. Multiply the resulting endpoints by the exact signed polynomial value, exchanging endpoints for a negative coefficient, and sum them. A strictly positive lower endpoint, a strictly negative upper endpoint, or the singleton interval [0,0] certifies the sign. An interval containing zero is not accepted as proof of a zero unless it is exactly [0,0]. Increase precision within the budget, otherwise abstain. No floating-point logarithms or powers are used by the solver.

Default per-sequence query budget is 20,000 sign queries shared by both lanes, unscaled exact sum bit bound is 65,536, dyadic precision limit is 2,048, and per-lane multiplicity limit is 64. These are selected algorithmic limits, not a wall-time or total-memory sandbox. Polynomial arithmetic, certificate search, and integer coefficient growth are not covered by a hard memory limit. Callers providing larger multiplicity limits also face Python recursion limits. On failure the implementation conservatively discards the partial partition of that lane, preserving its certified tail. A missing prefix cannot receive zero-free or globally nonnegative credit. Ultimate nonnegativity still follows from the two tail certificates.

## Independent crossing checks

For f(n)=(b+1)^n-2*b^n the strictly increasing normalized ratio crosses at n=ceil(log(2)/log(1+1/b)) when the quotient is nonintegral. For b=2^i, i in {20,40,80,160,512}, use exact Fraction bounds: even and odd alternating Taylor truncations of log(1+1/b), and log(2)=2*sum_{j>=0}(1/3)^(2j+1)/(2j+1) with a positive geometric tail upper bound. Divide positive bounds to obtain a rational interval contained strictly between successive integers. This independently certifies both parity-lane crossing positions, including absence of an exact zero. The oracle does not use the solver's dyadic exponentiation.

The four earlier close-base stress cases have a separate elementary check: for even n the coefficient on b^n is n^2-2n-1, and for odd n it is n^2+2n-1. At n=0 the sum vanishes, at n=2 the sum is (b+1)^2-b^2>0, and all other n>0 have positive coefficients. Thus all four full sign partitions are known independently. The earlier zero-budget control is solved with its budget restored, not under the original zero budget.

## Replay

Run from this directory:

    python3 skolem_isolation.py > /tmp/isolation.json
    diff -u skolem_isolation_receipt.json /tmp/isolation.json

Python 3.13.5 local replay twice: 1,795 small cases, four former huge-prefix cases, five new huge-crossing cases, all complete. 32,058 direct original-expression sign checks and 2,448 rational interval enclosure checks. Three forced abstentions (query, precision and multiplicity limits) retain certified tails and unknown global decisions. Largest crossing is approximately 9.29e153 (full integer in receipt), maximum dyadic precision 2,048 bits. The aggregate sign oracle used 15,808 queries, including the forced-abstention runs. Exact integer sum evaluation accounted for 5,410 queries; same-sign reasoning for 8,756; certified dyadic comparisons for 1,640; two ambiguous queries abstained. These heterogeneous counts are not equivalent-cost operations. The previous polynomial and dominance receipts reproduced byte-for-byte locally. Previous head b4a6f6cb65cdd1f9b54f60787add3c50f6ab6636 passed all three hosted workflows (48226254420, 48226263734, 48226263774). New isolation proofs are written mathematical arguments, not Lean-certified. No held confirmation roots were accessed and no training was performed.

The original source archive remains unavailable in the local runtime (DNS lookup of alpo.ge and huggingface.co returned no addresses); the prior source revision reference is retained. Original formal audits remain 0/41. Root and applicable research AGENTS.md lookups returned 404; the root Lean project is unchanged.

## Next gate

Prepare a Lean certificate calculus for the scaled-difference identity, sign monotonicity, dyadic interval products and the dominance bound, with an explicit checker for binary-search endpoint certificates. Extend the number field domain only after the integer-domain trust boundary is clear. For a proof-synthesis gym, use independent fresh families and compare proof construction with a symbolic oracle, including sign ambiguity and budget abstention. The present solver does not emit full independently checkable sign-partition proof traces.
