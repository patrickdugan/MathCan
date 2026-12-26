# ALPOGE-41: exact sign isolation for repeated and opposite integer roots

## Mathematical scope

Given P,Q in Z[X] and a nonzero integer r, define u(n)=P(n)r^n+Q(n)(-r)^n, n>=0. The result computes all zeros and signs of this sequence, in two parity lanes. It decides nonnegativity and ultimate nonnegativity in this restricted family. P or Q may be zero, and each polynomial can have arbitrary finite degree in the mathematical algorithm. This does not handle different absolute root magnitudes, complex roots, or general recurrences.

For n=2k the sign is the sign of (P+Q)(2k). For n=2k+1 it is sign(r) times the sign of (P-Q)(2k+1). Thus the problem reduces to computing sign intervals of a polynomial at nonnegative integer arguments. No huge exponential term r^n must be evaluated by the solver.

## Integer sign isolation proof

Normalize trailing zero coefficients. For nonzero F(X)=sum a_i X^i of degree d>=1, let M=max_{i<d}|a_i| and L=|a_d|. For any real x>1+M/L, the lower-degree terms have absolute sum at most M(x^d-1)/(x-1)<L*x^d (or zero if M=0). Hence F has the sign of a_d there. Use B=1+ceil(M/L); only integer indices 0 through B require analysis. Constants and the zero polynomial are handled directly.

On any finite integer interval [a,b], a nonconstant F has forward difference D(X)=F(X+1)-F(X) of strictly lower degree. Inductively compute the exact sign partition of D on [a,b-1]. An interval [c,e] of strictly positive (negative) difference implies strict increase (decrease) of F on the vertices [c,e+1] by telescoping sums. A zero difference interval gives a constant vertex sequence. Consecutive vertex intervals share one endpoint; assign that endpoint only to the earlier interval. On each strict monotone piece, multiply F by the direction sign and use two exact lower-bound binary searches for the first nonnegative and first positive value; these yield the negative, zero and positive runs. The induction starts at constants and singleton intervals. Concatenate, merge adjacent equal signs, and append the infinite tail. Every nonnegative integer belongs to exactly one run and has the assigned sign. The same argument certifies zeros, nonnegativity and ultimate nonnegativity in the parity lanes.

Each nonzero degree-d polynomial has at most d real zeros, so its integer sign partition has O(d+1) runs (a real zero can cause at most two changes through an integer zero). The recursive algorithm has O(d^2 log(B+2)) polynomial evaluations for degree d>=1, counting all difference levels; this is an evaluation-count bound, not a bit-complexity or runtime claim. Integer coefficient growth and evaluation sizes matter. The Python implementation also has ordinary recursion-depth and memory limits.

## Reproduction

python3 skolem_polynomial.py > /tmp/poly.json
diff -u skolem_polynomial_receipt.json /tmp/poly.json

Local Python replay passed:
- 3,125 coefficient-grid polynomials, 16,919 independent monomial-evaluation checks through and beyond the bound.
- 1,458 parity cases with signed bases and low-degree polynomials, 46,656 direct exponential-term sign checks and nonnegative/ultimately-nonnegative classifications.
- 128 factored polynomials with planted roots near 10^40, multiplicities allowed, a zero root, a negative root, and the strictly positive factor X^2+1. Exact root sets and 1,906 independent factor-sign probes matched. Maximum 9,225 Horner calls for a single large case.
- Four invalid inputs rejected. All diagnostics public; no confirmation access or training.

The mathematical proof is independent of the tests. The factored cases use an independently known complete root set, and the oracle tests do not claim full adversarial coverage of arbitrary integer polynomials. No Lean proof of the new algorithm has been checked.

## Source recovery and preliminary reading

The Hugging Face dataset card, file tree and two Skolem file pages are readable via the web again. Mirror revision b802f6173f961c8251ab4c7a54fe51ba2c985a9a was confirmed from the commit page:
https://huggingface.co/datasets/nielsr/alpoge-lean-statements/commit/b802f6173f961c8251ab4c7a54fe51ba2c985a9a

Relevant files (revision identified from the main tree; source read on main):
https://huggingface.co/datasets/nielsr/alpoge-lean-statements/blob/main/statements_only/SkolemProblem.lean
https://huggingface.co/datasets/nielsr/alpoge-lean-statements/blob/main/statements_only/SkolemPositivity.lean

SkolemProblem groups a decision claim, an effective representation of all zeros by finite indices and progressions, a computable explicit bound, periodicity past the bound, and positivity claims for simple recurrences. SkolemPositivity works with residue-class exponential-polynomial representations and proposes effective sign thresholds and positivity procedures. The restricted solver supplies explicit arithmetic examples of the zero-set and sign-classification interfaces. It does not verify any complete conjunct of either original source file. In particular it covers only a single absolute root magnitude; the general sign-threshold claim involves competing dominant terms of equal magnitude with complex phases, which requires additional mathematics. 

The independent commentary (draft 0.5, December 7) provides further context:
https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/

Container DNS still fails for both alpo.ge and huggingface.co. Full archive bytes, independent digest, exact per-file hashes and Lean elaboration remain unavailable; the semantic release ledger remains unpopulated. The mirror lists license other, so no third-party source is included.

## Next gate

Use a finite-difference sign partition as the induction target for a Lean checker, and compare a small exact reference implementation against the Python one. Then move to mixed distinct positive magnitudes: establish an explicit dominance threshold for the largest nonzero polynomial-exponential term before attempting any finite-search proof. Keep frontier statements outside training and avoid claiming a novel general Skolem theorem.
