# MCR-01: Resolution-inspired mathematical transfer

Status: original exploratory mathematics and finite checked fixtures; Lean candidates uncompiled. Date: 2026-12-07.

## Source custody

Primary announcement: https://www.math.ias.edu/~bhatt/resolutions/index.html
Public expositions: overview.pdf, res-local-uniformization.pdf, res-varieties.pdf at the same base URL. The announcement says the anonymous source compiled and warns that the LLM-written expositions may misrepresent it. They are leads, not gold theorem statements. No third-party archives or prose are redistributed here. Confirm source license and archive hashes before acquisition/redistribution. The upstream Lean toolchain is reported as 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; MathCan currently uses 4.35.0 with Init. Keep the upstream audit isolated.

## Mathematical kernels (written arguments)

1. **Valuation chambers.** For a finite nonempty support E in N^d, let w be nonnegative weights summing to one. Each linear form L_e(w)=e·w. The closed cells C_e={w:L_e(w)<=L_f(w) for all f} are rational polytopes covering the simplex, and the minimum is L_e on C_e. On intersections the selected forms agree by both inequalities. Any rational convex combination of cell vertices preserves the inequalities. For d=2, pairwise distinct affine crossings give at most binomial(|E|,2)+1 intervals; this is an upper bound for the chosen partition, not a claim of minimality. For monomial ideals in a polynomial ring, these are their monomial-valuation functions. A sum of general polynomials can cancel at tied valuations; do not equate arbitrary polynomial valuations to this minimum.

2. **Formal translations.** Over F_p, the coefficient of t^k in f(x+t) is the k-th Hasse derivative. For f=x^n it is binomial(n,k)x^(n-k). Composition of translations gives D_i D_j=binomial(i+j,i)D_(i+j), by comparing the t^i s^j coefficients of f(x+t+s). In characteristic p, D_1(x^p)=0 but D_p(x^p)=1. This illustrates why ordinary infinitesimal data can miss structure, without asserting any approximate-flow theorem.

3. **Valuation cancellation.** For nonzero integers a,b and prime p, v_p(a+b)>=min(v_p(a),v_p(b)) with v_p(0)=infinity. If v_p(a)<v_p(b), factor p^v_p(a) from both: the remaining first unit is nonzero modulo p while the other summand is zero modulo p. Equality follows. Equal valuations may cancel arbitrarily deeply, e.g. a=1,b=-1+p^N for N>=1. This is an exact negative control for inferring a valuation from termwise scales alone.

4. **Monomial chart substitutions.** Under y=x^k u, x^m-y^n=x^q(x^(m-q)-x^(kn-q)u^n), q=min(m,kn). This identity is exact. For k=1, m=3,n=2, the strict transform in this chart is x-u^2=0, a smooth affine line. The general identity alone supplies neither regularity of the transform nor global resolution. For k>1 it is an iterated chart substitution. Certify the other charts, saturation, boundary and transition maps before a geometric claim.

5. **Weighted monomial integral.** Let K(x)=prod_j x_j^(2a_j) and dmu=prod_j x_j^b_j dx_j on (0,1]^d, a_j>0,b_j>=0. By Tonelli for real s, the integral of K^(-s)dmu factors into product_j (b_j+1-2a_js)^(-1) in the convergence region s<lambda=min_j (b_j+1)/(2a_j). At the boundary a minimizing factor diverges. The meromorphic rational expression has pole order equal to the number of minimizing indices. This is a toy local zeta integral, illustrating the role of the Jacobian in singular learning. A global real log canonical threshold requires a suitable resolved cover, density and domain; a neural-network RLCT needs its own proof.

6. **Finite gluing obstruction.** A cycle with binary edge relations x_j XOR x_(j+1)=c_j has solutions exactly when XOR_j c_j=0. Choose x_0 and propagate; the final relation holds iff the XOR vanishes. Then there are exactly two solutions, else zero, though each edge is individually satisfiable. This is a toy cocycle obstruction. More general patching needs genuine compatibility, cover and preservation hypotheses.

## Cross-domain research tracks

| ID | Domain | Concrete next theorem/problem | Status and limit |
| --- | --- | --- | --- |
| MCR-02 | Tropical/convex geometry | d-dimensional rational chamber certificates, common refinements, cancellation witnesses; count cells and certify all vertices | extend MCR-01; do not claim efficient complexity in variable dimension |
| MCR-03 | Singular learning theory | compute zeta poles for monomial losses with pullback density and then explicit 2-variable polynomial losses | exact toy theorem above; model-specific RLCT remains open |
| MCR-04 | Algebraic dynamics | truncated Hasse-Schmidt identities, higher-order symmetries and stable ideals | formal identities are classical; approximate-flow existence requires independent proof |
| MCR-05 | Compactification/nonarchimedean geometry | normalized valuation simplex and gluing across faces, then inverse systems with explicitly checked compactness hypotheses | finite prototype is not a Berkovich/Thuillier compactification |
| MCR-06 | Verification and proof search | local certificates on overlapping states, consistency obstructions, preservation under a refinement relation, well-founded auxiliary ranks | finite gluing theorem; no general local-to-global theorem without compatibility |
| MCR-07 | Mechanistic interpretability | small polynomial/smooth proxy loss landscapes and rank-deficient parameterizations; exact singularity and symmetry certificates, then intervention tests | hypothesis only for real transformer activations |
| MCR-08 | Numerical/PDE reasoning | polynomial coordinate charts and rigorous weighted remainder/integrability certificates | explicit bounds and conditioning needed; chart existence is not numerical efficiency |
| MCR-09 | Topology and degenerations | explicit normal-crossing degenerations x*y=t, compare generic fibers and special fiber, construct combinatorial incidence complexes | basic examples first; no claim about smooth 4-manifolds |

The order is intentional: derive mathematics first, formalize each kernel, build typed proof tasks, then test whether a domain transfer yields something new. These are research hypotheses, not consequences of the announcement.

## Reproduction and evidence

- Run `node research/resolution_transfer/generate.mjs > /tmp/mcr01.jsonl` and compare byte-for-byte with raw_fixtures.jsonl (UTF-8, LF).
- 192 records in six families, 32 each. The generator was executed in the preparation environment and all assertions passed. Its finite checks do not certify the general theorems or the Lean file.
- Run `lake env lean research/resolution_transfer/ResolutionTransfer.lean` on the pinned MathCan toolchain, check the four axiom reports, and archive stdout, toolchain and commit. This has not been run at preparation time. The use of classical choice in the function gluing proof must be included in the axiom policy.
- The Lean file is isolated and not imported into the production library.

## Lean reasoner corpus contract

The JSONL is raw synthetic material, not a kernel-verified proof corpus. Every row has family, precise inputs, expected output, proof hint, evidence type and provenance. Every row is unpartitioned, explicitly unverified and ineligible for evaluation. Next: compile typed general lemmas; produce elaborated theorem statements and proof terms with exact toolchain, source hash, imports, transitive axiom set and dependency IDs. Store proof states and successful tactic transitions as a separate trace artifact. Include rejected claims (e.g. equal valuations imply no cancellation; locally satisfiable edges imply global satisfiability) with verified counterexamples. Group by theorem skeleton, dependency closure and generating mechanism before assigning train/dev/confirm; avoid mirrored or renamed duplicates across partitions. Freeze held-out roots before model experiments. Never label prose expositions or Python/JS outputs as Lean-checked.

## Upstream audit

Locate the declaration anchors reported in the expositions (strictLogResolutionTheorem, strong_embedded_local_uniformization, hasPolynomialFamily_of_notAbhyankar, existsStableChartAdaptedToAxesInAllAmbients, localRefinementUpToDim). Confirm names against source, inspect actual statements and hypotheses, extract dependency closures and transitive axioms with the pinned toolchain. Study the PF and stable-chart proofs first. Import only independently licensed material. Track explicit missing assumptions, especially F-finiteness, regular versus smooth centres, rank-one valuation and finite base changes. No claim of having performed the upstream audit.

## Agent continuation gate

Start with MCR-02 and MCR-03. Check this isolated Lean file and regenerate fixtures before expanding. Generalize chamber certificates to d<=4 with exact rational arithmetic; independently certify coverage via a triangulation or a sound polyhedral method. For MCR-03 give at least one nontrivial blowup with Jacobian, chart overlaps and analytic integral comparison. Keep exact theorems, finite checks and conjectures in distinct records. Commit proof receipts and a family-level split manifest before any model training. No GPU or QPU needed for these stages.
