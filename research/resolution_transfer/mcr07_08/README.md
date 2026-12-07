# MCR-07/08: auxiliary ranks and higher-dimensional positive Newton integrals

2026-12-07. Independent mathematical exercises inspired by the Resolution announcement (https://www.math.ias.edu/~bhatt/resolutions/index.html). Written proofs use standard graph and polytope results. Exact finite arithmetic is checked separately. No claim to reproduce the upstream proof.

## MCR-07: plateau-ranking theorem

Let S be a finite nonempty set, E a directed relation, p:S->N. A secondary q:S->N makes (p,q) decrease strictly in lexicographic order on every edge iff p never increases and each equal-p induced graph is acyclic. Necessity: lexicographic decrease implies p never increases, and a plateau cycle would force q(x)>q(x). Sufficiency: let q(x) be the maximum number of edges in a path starting at x using only equal-p edges, including the zero-length path. Acyclicity makes it finite; an equal-p edge x->y extends every path from y by one edge without repetition, so q(x)>=1+q(y). Along a primary-decrease edge no secondary restriction is needed. For any other feasible q', applying its inequalities along a longest plateau path shows q'(x)>=q(x). Hence q is pointwise minimal.

Choose M=1+max q. The scalar R(x)=M*p(x)+q(x) strictly decreases on all edges, since a primary decrease contributes at least M and the greatest possible secondary increase is M-1. Every path length from x is <=R(x). A second bound independent of gaps in the values of p is sum_{a in p(S)}(H_a+1)-1, where H_a=max_{p(x)=a}q(x). Proof: a path has at most one consecutive block at each visited level, with <=H_a+1 vertices in that block. The bound is attainable on serially connected longest plateau paths. This statement is finite; infinite transition systems may need genuine well-founded ordinal ranks, and even well-founded infinitely branching relations need not have finite path-length bounds.

### Observation quotient obstruction

For an observation map o:S->O, form the quotient graph with an edge o(x)->o(y) for every edge x->y. A cycle (including a loop) in that graph rules out any strictly decreasing scalar rank factoring through o. Conversely, for a finite quotient graph without cycles the longest-path rank works. A terminating hidden graph can have a cyclic quotient: x0->x1->x2 with observations A,B,A. Lifting to hidden state separates the two A occurrences. This is an abstraction obstruction; a genuine cycle cannot be made terminating by any sound bookkeeping. The full transition graph is given explicitly. No inference from partial trajectories is asserted.

### Verifier

72 cases across feasible, plateau-cycle and primary-increase categories. Independent transitive closure and bounded-walk relaxation detect cycles; explicit cycle witnesses or longest paths certify rejection/acceptance. Exhaustively replay all 512 directed graphs (self-loops included) on three states for each of three primary-label assignments. An increase in supplied p rejects that lexicographic ranking even when the actual graph is acyclic; output separately records termination. Feasible lifted fixtures deliberately contain observation quotient cycles. The first attempted replay caught a fixture-generation error: for odd state counts the first two intended plateau states had different primary labels. Corrected by grouping adjacent indices into equal-primary pairs before successful replay. The odd-indexed primary-increase cohort includes deliberately terminating graphs.

## MCR-08: positive Newton integral in arbitrary finite dimension

Let d>=1, E a finite nonempty set of nonzero nonnegative integer exponent vectors, c in (0,infinity)^d, and A_e>0 fixed. Set K(x)=sum_e A_e*x^e, dmu=prod x_i^(c_i-1) dx_i on the positive unit cube. Consider the real integral Z(s)=integral K^(-s)dmu. Put m(w)=min_e e·w.

Define the unbounded polyhedron P={w>=0 : e·w>=1 for all e}, the finite positive optimum lambda=min_{w in P} c·w, and the compact optimal face F={w in P:c·w=lambda}. Feasibility follows by taking all w_i large; c>0 gives compact sublevel sets and positive optimum. An optimum has m(w)=1 (otherwise divide by m(w) to improve). Scaling proves lambda=min_{w>=0,m(w)>0} c·w/m(w).

**Theorem (real convergence and divergence order).** Z(s) is finite iff s<lambda. As s approaches lambda from below, it is bounded above and below by positive constants times (lambda-s)^(-k), where k=1+affine_dim(F)=dim(span F). This is a real asymptotic order; meromorphic continuation and neural learning coefficients need separate hypotheses.

**Proof.** Put X_i=-log x_i. The density becomes exp(-c·X)dX, and K is comparable to exp(-m(X)) by the minimum and sum of the positive coefficients. For s near lambda comparison constants are uniform; for fixed s the same comparability holds. On each full-dimensional minimizer cone C_e={X>=0:(f-e)·X>=0 for all f}, m=e·X. The full-dimensional closed cones cover the orthant: generic positive points off nontrivial equality hyperplanes are dense. Intersect each cone with sum X_i=1, giving a compact rational polytope. Use a vertex triangulation, e.g. pulling triangulation, and cone each simplex to the origin. The resulting full-dimensional simplicial cones have disjoint interiors within each cell. For linearly independent normalized rays r_1,...,r_d, substitute X=sum_j u_j*r_j. The exact dominant-integrand contribution is
|det(r_1,...,r_d)| * product_j (c·r_j - s*m(r_j))^(-1)
if all factors positive; otherwise it diverges. A ray with m=0 has c·r>0; all others have c·r>=lambda*m(r). Thus s<lambda gives convergence. The critical cone G={X>=0:c·X=lambda*m(X)} is exactly the cone over F: nonzero X in G has m(X)>0, and X/m(X) lies in F; the converse is immediate. G is convex because c·X-lambda*m(X) is convex nonnegative and homogeneous. Its dimension equals 1+affine_dim(F) since F lies in c·w=lambda>0. Each critical face in a minimizer cone is cut out by the nonnegative linear form c-lambda*e; in a simplicial subcone the face is generated precisely by the critical rays. Their finite union covers G. A finite union of linear subspaces of dimension <dim(G) cannot contain a convex cone with nonempty relative interior in its span. Hence the maximum critical-ray count is dim(G). At least one full-dimensional cone has a critical ray; for s>=lambda its integral diverges. Approaching lambda from below, each critical denominator vanishes linearly, each other factor tends to a positive constant, and the largest critical-ray count dominates the finite positive sum. The proof uses standard finite-dimensional polytope triangulation; the implementation does not construct the triangulation.

### Exact certificates

1. Enumerate LP vertices by choosing d active constraints from w>=0 and e·w>=1, solving nonsingular systems in rational arithmetic and retaining feasible points. Compact optimal face F has vertices that are vertices of P. Obtain lambda and rank of optimal vertex vectors.
2. Independently formulate normalized chamber constraints sum w=1 and d-1 active inequalities; keep full-dimensional cells (vertex span rank d). Find minimum c·r/m(r) over rays with m>0 and maximum critical-ray rank per cell. Compare to LP. The two formulations share the exact rational linear solver; they are different mathematical certificates rather than independent implementations of arithmetic.
3. 56 fixtures in d=3,4, including eight analytic controls with orders 1 through 4 and 48 varied supports/weights. Mixed signs can create additional cancellation singularities and require separate analysis.

### Examples

- x²+y²+z²: lambda=3/2, k=1.
- x²y²z²: lambda=1/2, k=3.
- x²y²+z²: lambda=1, k=2.
- (x²+y²)(z²+w²): lambda=1, k=2. At optimum each pair within a block is equal and the block values sum to 1/2. F is a line segment.
- x²y²z²+w²: lambda=1, k=3.
- x²y²z²w² with density y*w: c=(1,2,1,2), lambda=1/2, k=2.

The LP separates radial threshold from the dimension of the critical face, an exact mathematical task for parametric optimization and singular statistical models. For applications to BPD or low-rank adapters, derive an actual positive-monomial local loss comparison and justified density. Signed and nonpolynomial losses are outside this theorem as stated.

## Evidence and next gates

Replay with node research/resolution_transfer/mcr07_08/generate.mjs > /tmp/mcr07_08.jsonl 2> /tmp/mcr07_08.json and compare both archives. All arithmetic is exact (BigInt rationals and small integer graph operations). 128 raw records; all unpartitioned and ineligible for evaluation. The prior 15 Lean declarations passed hosted run 47746147271 (8 axiom-free; 7 using standard Lean axioms). This tranche includes eight candidate Lean declarations in AuxiliaryNewton.lean; its own CI verification is required. Formalize scalar ranks and path bounds, then convex geometry and integration in a dedicated Mathlib workspace. A proof corpus admission gate must group theorem skeletons and archive elaborated proof states. No record has been promoted to a verified training split.
