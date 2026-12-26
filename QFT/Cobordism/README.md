# Cobordism and finite tensor contractions

Reference: Jacob Lurie, *On the Classification of Topological Field Theories*, arXiv:0905.0465 (2009), https://arxiv.org/html/0905.0465v1, especially §§1.1–1.2 and 2.3–2.4. The paper sketches the cobordism hypothesis: evaluation at a framed point determines a fully extended framed TQFT in a suitable symmetric monoidal higher category, through its fully dualizable objects. Orientation and other tangential structures require compatible symmetry data.

For the ordinary oriented 2D case, a commutative Frobenius algebra (A,m,eta,Delta,eps) determines a symmetric monoidal functor from oriented bordisms. The classification in this setting is distinct from the fully extended result. For a connected closed surface of genus g,

    Z(Sigma_g) = eps (m Delta)^g eta(1).

## IX-TQFT-01

Computational source and exact receipt at [Hybrid Notebook commit e6b9a36](https://github.com/patrickdugan/hybrid-notebook/tree/e6b9a366c7bc63cdc0bd8def1b8abdc356a5d382/research/ix_tqft_01).

Rank-two algebras:
- Split Q[x]/(x^2-1), trace eps(1)=3, eps(x)=-1; primitive idempotents (1+x)/2 and (1-x)/2 have trace weights 1 and 2. Thus Z(Sigma_g)=1+2^(1-g).
- Dual numbers Q[x]/(x^2), trace eps(1)=0, eps(x)=1. Delta(1)=1 tensor x + x tensor 1, Delta(x)=x tensor x. H(1)=2x and H(x)=0; Z(Sigma_1)=2, and all other genera give zero.

The exact restricted-grammar pilot passed 3,065 assertions, including 896 perturbation remainder checks. Two repeated passes over 224 seeded diagrams per algebra yielded 882/896 topological cache hits, 654/896 literal hits. Simulated miss-only local tensor kernel arithmetic fell from 31,690 uncached operations to 382 topological-cache operations (13,732 literal-cache operations). Cache-key work, BigInt bit complexity, timings and RSS are excluded. The independent direct genus formula is stronger than dense contraction in this small model. No generic efficiency conclusion follows.

## Perturbation and boundary of the quotient

Perturb m by delta R with R(1,1)=x, R(x,x)=1 and zero cross terms. The same-genus quotient becomes unsafe. At delta=1/16 the genus-two nested and serial diagrams yield 3217/2048 and 3251/2048 in the split algebra; dual numbers give 1/256 and 0.

For each diagram, D is its first derivative at delta=0. Using induced l1 operator norms and the infinity norm for the counit,

    |Z(delta)-Z(0)-delta D|
      <= ||eps||_infty ||Delta||_1^g [(1+|delta|)^g -1-g|delta|].

Proof: expand the product over the g multiplication slots; order-zero and order-one terms cancel, every term of order j has norm at most ||eps||_infty ||Delta||_1^g |delta|^j, and there are binomial(g,j) such terms. The unit, unperturbed multiplication and R have norm one. Permutations preserve the norm. This derivation is restricted to the benchmark grammar.

## Lean certificate candidate

`FiniteFrobenius.lean` states the integer-scaled coefficient identities for both algebras (unit, counit, symmetry, associativity, coassociativity, Frobenius), and explicit genus-two counterexamples at both tested scales. It uses finite Bool case analysis and kernel decision procedures, with no Mathlib dependency.

    lean QFT/Cobordism/FiniteFrobenius.lean

The source was authored but not locally compiled: Lean is unavailable in the authoring environment. Treat its proof status as pending until the standalone checker succeeds. The JavaScript coefficient and perturbation audits were executed and passed. This finite certificate does not formalize the general 2D classification theorem, the norm remainder theorem, or the cobordism hypothesis.

## Proposed follow-up

Test open boundary maps and disconnected components, canonical graph keys, mixed perturbations and certified error-budget reuse. Compare end-to-end cost with direct evaluation, standard contraction, and literal caching. Retain false-hit controls. No live QPU work is required.
