# ALPOGE-41: mixed integer-root dominance certificates

## Scope

For a finite collection of integer polynomials P_i and nonzero signed integer bases r_i, consider u(n)=sum_i P_i(n) r_i^n for n>=0. Group equal bases after splitting n=2k+j, j in {0,1}: the polynomial attached to b=r_i^2 is the sum of r_i^j P_i(2k+j) for all matching i. Remove identically zero polynomials. This includes cancellation of the largest magnitude on one parity. The zero lane is identically zero.

For each nonzero lane f(k)=sum_i C_i(k)b_i^k, all b_i are distinct positive integers. The following explicit certificate gives its eventual strict sign without evaluating exponentials at the certified index.

## Dominance lemma

Let B be the largest surviving base, P its polynomial, d=deg P, L=abs(leading coefficient P)>0. Define h=max(1,ceil(2*sum of absolute lower-degree coefficients of P / L)). For k>=h, the sum of absolute lower-degree terms is at most (L/2)k^d. Consequently P(k) has its leading sign and abs(P(k))>= (L/2)k^d. In a single-base lane h suffices.

Otherwise let b be the next largest base, S the sum of absolute coefficients of all competing polynomials, and e=max(0,max_i deg C_i-d) over competitors. For k>=1 their total absolute contribution is at most S*k^(d+e)*b^k.

Choose t=ceil(b/(B-b))>=1. Bernoulli's inequality gives (B/b)^t >= 1+t(B-b)/b >=2. For m=floor(k/t), (B/b)^k>=2^m and k<t(m+1). It therefore suffices that

    L*2^m > 2*S*(t*(m+1))^e.

Find an integer m0>=max(1,2e) satisfying this inequality. Such m0 exists because exponential growth eventually exceeds polynomial growth. Moreover 2^m/(m+1)^e is strictly increasing for m>=max(1,2e): its successive ratio is 2*(1-1/(m+2))^e >= 2*(1-e/(m+2))>1. Thus doubling followed by binary search finds a sufficient m0, and the inequality holds for every m>=m0. For every k>=N=max(h,t*m0), the largest-base term strictly dominates the other terms in absolute value. The sign equals the sign of the leading coefficient of P.

The certificate (N,sign,m0) is checked using the original grouped polynomials and integer inequalities; a different sufficient m0 is allowed. The implementation compares bit lengths before materializing a power of two, so a large proposed exponent in this comparison need not allocate a huge shifted integer. Verification shares the bound formulas and exact arithmetic with the generator; it is a separately invoked predicate rather than an independently implemented mathematical proof. The certificate applies to a normalized lane (positive distinct sorted bases and nonzero normalized coefficients), as produced by lanes().

## Decision and resource limits

The certificate decides ultimate nonnegativity by checking both eventual signs. Exact evaluation of k=0,...,N-1 completes the zero set and nonnegativity decision; the mathematical algorithm terminates for the stated domain with no imposed resource limit. The implementation imposes a configurable prefix term-count cap (default 4096 per lane). An incomplete prefix leaves unknown answers as None unless an evaluated term or certified tail already supplies an existential witness or a negative counterexample. A certified zero tail is an arithmetic progression; certified strictly signed tails contain no zeros. Prefix completeness is reported separately from any Boolean decision. The cap is not a wall-time or memory bound; large input coefficients and exponent evaluations can be expensive.

This generalizes the previous same-absolute-magnitude implementation. It is a constructive elementary restriction of the Skolem and positivity problems, not a new result on general integer linear recurrence sequences. Arbitrary algebraic characteristic roots (including complex phases) remain outside the domain. For integer-root recurrences with zero characteristic roots, their finite transient must first be separated; this module takes explicit exponential-polynomial representations with nonzero roots. No Lean certification of this new bound has been obtained.

## Replay

Run from this directory:

    python3 skolem_dominance.py > /tmp/dominance.json
    diff -u skolem_dominance_receipt.json /tmp/dominance.json

Local Python 3.13.5 run: 1,799 cases, 3,598 verified tail certificates, 10,794 rejected certificate mutations, 12,506 direct original-sequence prefix checks, 17,950 direct tail checks, 1,794 full-decision oracle comparisons. These direct checks use the original ungrouped expression and independent monomial evaluation. Five prefixes are deliberately unresolved (four close-base stress cases and a zero-budget control). The eight huge-tail certificates are checked algebraically only, not by directly evaluating at their enormous thresholds. The largest threshold is a parity-lane index of 248455278346253496094626421561768113341508532305920. Four malformed inputs were rejected. The fixture seeds are public; no confirmation data or training.

Previous head 94ab9ea3f521b95c3cd5c64b0b851cb2b13674a0 passed hosted workflows 48223865064, 48223871101 and 48223870936, including the elementary Lean prerequisite audit. The new proof is a written mathematical derivation and Python replay; that earlier Lean pass does not certify this bound. Root/research/research-alpoge41 AGENTS.md checks returned 404. Original archive DNS resolution still fails in the container; the pinned mirror revision in SKOLEM_POLYNOMIAL.md remains a source reference, not a verified byte inventory.

## Next gate

Use the discrete operator f(k+1)-B f(k), where B is a positive surviving base, to reduce total polynomial-exponential multiplicity. Its sign controls monotonicity of f(k)/B^k. Investigate recursive sign isolation with exact comparisons and resource accounting before claiming a solution to the huge finite prefixes. Formalize the Bernoulli and polynomial coefficient bounds in Lean with no new axioms. The new tail certificate enables a useful abstraction-selection gym; keep original Alpoge statements outside training.
