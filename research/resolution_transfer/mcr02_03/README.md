# MCR-02/03: Rational valuation chambers and weighted singular integrals

Date 2026-12-07. Continuation of MCR-01. Original mathematical transfer inspired by the Resolution announcement (https://www.math.ias.edu/~bhatt/resolutions/index.html). No dependence on the upstream Lean development and no claim to reproduce its proofs.

## MCR-02: rational tropical certificates

Let E=(e_i) be a finite nonempty indexed list of integer vectors in dimension d, and Delta={w>=0,sum w=1}. The closed minimizer cell C_i consists of w in Delta with (e_j-e_i)·w>=0 for all j. Ties, duplicate exponents, and lower-dimensional cells are retained.

**Theorem (cover and affine restriction).** Every w in Delta has at least one minimizing index (finite minimum), hence belongs to a C_i. On C_i the minimum equals e_i·w, and on C_i intersect C_j both forms agree. The cells are compact rational polytopes, including empty cells. Different cells can coincide on lower-dimensional faces or both be empty. Equality of the linear forms throughout Delta implies e_i=e_j by the simplex vertices.

**Vertex certificate theorem.** Let H_i be all coordinate halfspaces and the comparison inequalities. Enumerate every choice of d-1 rows from H_i, add the simplex equality, solve the square rational system whenever nonsingular, and keep feasible points. This enumerates exactly the vertices of C_i. Proof: a feasible point with d linearly independent active equations cannot be a nontrivial convex combination of other feasible points (active inequalities must vanish at both endpoints; full rank forces equality). Conversely, if active rows together with the equality have rank <d, choose a nonzero common null direction; because there are finitely many inactive inequalities with positive slack, sufficiently small positive and negative moves remain feasible. The point is not extreme. Any nonempty bounded polyhedron is the convex hull of its vertices (standard finite-dimensional polytope theorem); thus an empty enumerated vertex set certifies emptiness. These arguments include lower-dimensional chambers because active constraints still span at a vertex.

A finite certificate consists of the halfspaces and the complete deduplicated vertex list. Coverage is proved by the finite minimum argument, not by sampling. Vertex completeness is proved by exhaustive active basis enumeration. The finite implementation cross-checks rational Gaussian elimination with a separate determinant/Cramer computation and integer-cleared inequality evaluation. It also replays every rational simplex grid point with denominator 8 to check all minimizing indices. It does not independently formalize the bounded-polyhedron convex-hull theorem. Complexity of this direct enumeration is combinatorial: per cell O(binomial(d+m,d-1)) square systems before arithmetic cost, where m=|E|. No polynomial-time claim in variable d.

**Transfer.** For affine energies or tropical costs with an explicit finite candidate list, the same certificate describes optimal policies throughout parameter regions. A fixed ReLU pattern uses a related polyhedral representation but requires its own activation constraints and network recursion. Chamber counts alone say nothing about inference speed. In a polynomial over a valued field, ties permit cancellation: e.g. x-y at x=y, while both terms have equal finite valuation. A monomial ideal valuation and the valuation of a polynomial must remain distinct.

## MCR-03: two weighted polynomial zeta families

Let a,b positive integers, r,t nonnegative integers, and measure x^r y^t dx dy on the open positive unit square. We investigate K_+=x^(2a)+y^(2b) and K_-=(x^a-y^b)^2, with real zeta integral of K^(-s). Put B=b(r+1)+a(t+1), R=B/(2ab).

**Two exact power charts.** Split the square into S1={x^a>y^b} and S2={x^a<y^b}; equality has Lebesgue measure zero, including when the integrand is infinite there. Chart 1: (x,y)=(u^b,u^a v). Chart 2: (x,y)=(u^b v,u^a), for 0<u,v<1. The first has inverse u=x^(1/b), v=y/u^a and the second inverse u=y^(1/a), v=x/u^b. Each is a smooth bijection with smooth inverse on its open sector. Their closures meet along v=1 with the same u, and u=0 collapses to the origin. These are real weighted power-sector maps; we do not assert they define a scheme-theoretic blowup.

The absolute Jacobians are b*u^(a+b-1) and a*u^(a+b-1). In chart 1 the pulled-back weighted density is b*u^(B-1)*v^t du dv; chart 2 is a*u^(B-1)*v^r du dv. K_+ becomes u^(2ab)*(1+v^(2b)) or u^(2ab)*(1+v^(2a)). K_- becomes u^(2ab)*(1-v^b)^2 or u^(2ab)*(1-v^a)^2.

**Theorem (sum).** Z_+(s) converges iff s<R. For s<R, Tonelli and change of variables give
Z_+(s)=[b*A_(b,t)(s)+a*A_(a,r)(s)]/(B-2ab*s),
where A_(n,k)(s)=integral_0^1 v^k*(1+v^(2n))^(-s) dv.
Each A is finite, positive and continuous for all finite real s, by boundedness and dominated convergence on compact s intervals. Thus the leading real divergence as s approaches R from below is simple: (R-s)*Z_+(s) tends to a finite positive constant.

**Theorem (cancellation).** Z_-(s) converges iff s<L=min(R,1/2). The same factorization holds with A replaced by D_(n,k)(s)=integral_0^1 v^k*(1-v^n)^(-2s) dv. The identity (1-v^n)=(1-v)*(1+...+v^(n-1)) gives 1-v<=1-v^n<=n*(1-v). The weight near v=1 is bounded above and below by positive constants. Near v=0 the weight is integrable for k>=0. Hence D is finite exactly when s<1/2. For s>=0 it is comparable near v=1 to the elementary integral of (1-v)^(-2s); the bounds are uniform as s approaches 1/2 from below. It grows on the order of (1-2s)^(-1). For negative s, K^(-s) is bounded on the square. The radial factor is finite exactly when s<R. Positivity prevents cancellation between sectors. Therefore the divergence order is 1 if R differs from 1/2 and 2 if R=1/2, in the sense of upper and lower positive multiples of (L-s)^(-order). This proves real convergence and divergence orders. Meromorphic continuation is a separate analytic obligation if using the terminology of complex poles.

### Examples
- a=b=1, r=t=0: K_+=x²+y² has threshold 1; K_-=(x-y)² has threshold 1/2 because of the diagonal.
- a=b=2, r=t=0: K_-=(x²-y²)² has threshold 1/2 with order 2, from radial/angular degeneracy.
- a=3,b=2,r=t=0: K_-=(x³-y²)² has threshold 5/12 with order 1. The cusp is radial-limited in this measure.
- a=b=8,r=t=0: the sum has threshold 1/8; cancellation has the same threshold and order 1.

The chart Jacobian is essential. For the cusp, dropping its u-power would give a spurious radial threshold 1/12 instead of 5/12. This is a negative control for automated change-of-variable reasoning. The difference family also shows why min-of-exponents alone misses cancellation along tied terms. The divergence order controls the logarithmic correction in suitable local learning asymptotics only under the hypotheses of a singular learning theorem; we make no neural-network learning coefficient claim.

## Finite evidence and training contract

The generator uses exact BigInt rationals. It enumerates 24 supports in each of d=2,3,4 and 64 parameter choices per polynomial mode (128 total). It checks determinant/Gaussian agreement, all feasible vertex lists, exact grid minimizers, and polynomial/weighted-density pullbacks at rational points. It also checks strict convergence inequalities around each threshold. It does not numerically integrate improper integrals or formally prove the analytic theorems. The written proofs explain the infinite results; the finite replay tests the implementation.

Run `node research/resolution_transfer/mcr02_03/generate.mjs > /tmp/mcr02_03.jsonl 2> /tmp/mcr02_03_receipt.json`, compare both files with the archived files. Requires Node >=18, CPU only, no dependencies. Every raw record is marked unverified for Lean and ineligible for evaluation. Use family-level held-out splits; avoid mirrored chart/coordinate permutations and duplicate theorem skeletons crossing split boundaries. The entire upstream Resolution archive is still a separate source/licensing/axiom-audit task.

## Next formalization and extensions

1. Verify the prior isolated MCR-01 Lean candidate file; compile the MCR-02/03 algebraic lemmas independently. MathCan is pinned to Lean v4.35.0 with Init. A real-analysis formalization needs a separately pinned Mathlib workspace; do not conflate proof layers.
2. Extract explicit rational vertex certificates and develop a checker theorem over an ordered field. Generalize to affine forms via a homogenizing coordinate, then compare subdivision complexity and dominance pruning.
3. Formalize chart substitution, absolute Jacobian and endpoint inequalities, then the integral factorization and convergence theorem using real analysis. Add nontrivial loss families with mixed monomials, e.g. x^4+x^2*y^2+y^6; investigate Newton polygons and coefficient cancellation.
4. MCR-04: Hasse-Schmidt composition, truncated flow symmetries, cancellation obstructions. MCR-05: normalized valuation boundaries and gluing. Release verified proof-state traces to the Lean reasoner pipeline only after axiom/dependency audit and split freezing.

### Generator correction
The first run used the low bits of an LCG, producing excessive duplicate support vectors. The archived final replay uses the upper bits and asserts 24 distinct unordered supports per dimension. A deliberate equality-only minimizer tests lower-dimensional chambers in every dimension. The original receipt is retained in Git history and superseded by the corrected receipt.
