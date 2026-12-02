# CRR-01: Complexity implications and cryptographic readiness
Date: 2026-11-30. Status: mathematical note and public-claim docket, not an independent audit of the cited preprints.

## Decision versus search
For integers N >= 2 encoded in binary, use the unique nondecreasing list of prime factors, encoded with a canonical polynomial-length padding convention. Its length is polynomial in the input size; primality is deterministically polynomial-time decidable and multiplication verifies the list. For each valid input and prefix p, the language asking whether this unique encoding begins with p has a unique accepting witness when true; its complement has the same unique factorization as witness when false (handle malformed inputs deterministically). Thus this prefix language lies in UP ∩ coUP. If P = UP ∩ coUP, recovering the factorization by polynomially many prefix queries is in FP.

For a family of efficiently represented cyclic groups with canonical encodings and polynomial-time group operations, consider valid inputs (G, Q, q) with G of known prime order q and Q in <G>. The unique canonical exponent a in [0,q) is a polynomial-length witness with a polynomial-time verification. On this promised domain the analogous prefix decision problems have unambiguous certificates on both sides. To turn this into an ordinary language claim, specify a polynomial-time decidable valid-instance domain, or explicitly work in the corresponding promise classes. A uniform deterministic polynomial-time prefix decider gives a polynomial-time search algorithm. This argument does not give a decider.

Likewise, for a uniform polynomial-time computable length-preserving permutation, unique inverse witnesses make prefix decision belong to UP ∩ coUP. Equality with P would give worst-case polynomial inversion. The statement is about a precise uniform model, not a claim about every cryptographic primitive or concrete polynomial constants.

## Representation and fixed points
A polynomial bound in explicit dimension d need not be polynomial in the original description length b when d is exponential in b. A succinct fixed-point reduction must charge representation construction, oracle calls and evaluation, bit precision, decoder cost, uniformity, and verification. The existence of a mathematical quotient alone supplies none of these complexity bounds. See MathCan #304 and PR #307 for the separate contraction and representation program.

## Public claim docket (prior weekly survey; independent proof replay not performed here)
- OpenAI, 2026-11-24, [strongly polynomial linear programming](https://github.com/openai/math/tree/main/preprints/Strongly-polynomial-linear-programming-November-24-2026). Separately audit the formal LP scope and game corollaries.
- Google Cogentic, 2026-11-25, [integer factorization](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/integer_factorization). Review release artifacts, exact machine model, and leading constants before concrete security estimates.
- Zhejiang authors, [IACR ePrint 2026/3020](https://eprint.iacr.org/2026/3020), November 2026. Track the claimed classical ECDLP result, dependencies and independent semantic verification separately.
- [Independent ETH verification](https://github.com/unaltuzun/exponential-time-hypothesis-verify). A kernel replay of one theorem does not automatically certify stronger tensor-contraction statements used elsewhere.

Publication is evidence of a claim. A reproducible kernel proof with matching formal statement, an independent bit-complexity audit and a concrete parameter assessment are separate gates. A public absence of evidence supplies no evidence of private breakthroughs.

## Defensive consequences
An efficient classical factoring result threatens ordinary RSA key assumptions; a sufficiently efficient general discrete-log algorithm threatens discrete-log-based signature assumptions, including ECDSA and BIP-340. Both are conditional consequences. Neither the class membership nor a theorem about explicit parity games establishes a practical attack. Asymptotic subexponential bounds require constants and crossover analysis.

Maintain inventory, versioned authorization, authenticated key rotation, rollback-resistant durable recovery, and tested migration plans. Treat existing Bitcoin spending rules, adaptor signatures, Lightning channels and proof-system assumptions as separate dependencies. No production policy changes follow from this note.

## Acceptance
Independent reviewers should pin manuscript revisions, validate theorem statements and axioms, review the input domain, and assess bit costs. Mark a concrete security estimate only when independently supported. This note supplies mathematical arguments; no new Lean compilation or numerical cryptanalysis is claimed.
