# MCR-09/10: degeneration, incidence homology and cocycle obstruction

2026-12-07. MathCan independent mathematical transfer inspired by the public Resolution project (https://www.math.ias.edu/~bhatt/resolutions/index.html). Written arguments and exact finite certificates. No use of the upstream Lean archives; no claimed resolution theorem or new topological theorem.

## MCR-09: normal-crossing degeneration

For n>=2 consider X_t={x in C^n: product_i x_i=t}. If t!=0, eliminating x_n gives an algebraic isomorphism X_t=(C*)^(n-1). Radial projection of each nonzero complex coordinate onto its unit circle gives a deformation retract onto (S^1)^(n-1). The product CW decomposition of the torus, or the Kunneth theorem over a field, yields b_j=binom(n-1,j). The integral homology is free with these ranks. Generic Euler characteristic is zero. For t=0 the union of coordinate hyperplanes is contracted by H(x,u)=(1-u)x. Its ordinary homology has b0=1 and all higher ranks zero. Its Euler characteristic is one. These are ordinary homotopy and homology statements; no assertion about compactly supported cohomology, a proper degeneration, or a specialization map on cohomology is made.

The central fiber has n irreducible coordinate hyperplanes. Every nonempty subset of them intersects in a connected affine coordinate subspace, including the intersection of all n at the origin. The dual intersection complex (one simplex for each such intersection) is the full (n-1)-simplex. In contrast to the generic torus, this combinatorial complex is contractible. The full dual complex happens to have the same ordinary Betti numbers as this central fiber, by separate arguments. A dual complex does not generally determine a fiber's topology. The central fiber is an affine nonproper normal-crossing example; there is no general semistable reduction conclusion here.

### Truncated incidence complexes

For 0<=k<=n-1 retain all subsets of size at most k+1, forming the k-skeleton of the simplex. This is an abstract missing-intersection model; it does not represent the central fiber of the displayed family when k<n-1. In any field, the oriented simplex chain boundary deletes each vertex in turn with alternating sign. Each double deletion cancels in the next boundary, giving boundary squared zero. The augmented full simplex complex is exact, via contraction by coning to a fixed vertex. For k<n-1, truncation preserves exactness below k; the dimension of reduced H_k is binom(n-1,k+1). One derivation: rank of boundary_j in the augmented full simplex is binom(n-1,j), from exactness and Pascal recursion starting with augmentation rank one. Then ker boundary_k has dimension binom(n,k+1)-binom(n-1,k)=binom(n-1,k+1). With the augmented convention this includes k=0 (ordinary b0=n). For k=n-1, reduced homology vanishes in every degree.

The implementation enumerates all faces and builds signed boundary matrices, replays boundary-square-zero, computes modular ranks and Euler characteristics, and checks the formula in dimensions n=2..7 across p=2,3,5. It records generic torus Betti numbers via their written argument and central fiber contraction, not via a numerical topology solver. It is a finite test of incidence homology, not a computation of a continuous specialization map.

## MCR-10: finite cocycle and gluing theorem

Let K be a finite simplicial complex and F=F_p for a prime p. Fix ascending vertex order on oriented edges and triangles. Define d0 on vertex potentials f by (d0 f)(u,v)=f(v)-f(u). Define d1 on oriented edge cochains a by (d1 a)(u,v,w)=a(v,w)-a(u,w)+a(u,v). Then d1 d0=0 by telescoping. Thus H^1(K;F)=ker d1 / im d0, with dimension |edges|-rank d1-rank d0. All dimensions here are over F; they may depend on p.

**Forest certificate theorem.** An edge cochain a is an exact coboundary iff its integral around every oriented closed edge path is zero. It suffices to check the fundamental cycles of a spanning forest of the 1-skeleton. Proof: choose a root potential zero in each component, and integrate a along the unique tree path from the root. The potential gives a on all tree edges. For each non-tree edge (u,v), let delta=a(u,v)-(f(v)-f(u)). The directed edge u->v followed by the forest path v->u has integral delta. All such deltas zero implies a=d0 f on every edge. Conversely a coboundary telescopes around every closed path. Potentials realizing a are unique up to a constant in each connected component.

**Closure vs exactness.** A cochain with nonzero triangle defect is nonclosed, hence cannot be exact. A closed cochain with a nonzero cycle integral represents a nonzero class in H^1. A graph cycle may be filled by triangles; closure forces integrals to vanish around triangle boundaries and all their linear combinations. This gives explicit positive and negative proof tasks: construct a potential, exhibit a nonzero closed-loop integral, or find a triangle violating closure. Under gauge shift a->a+d0 g all triangle and closed-loop integrals are invariant. This models additive compatibility for transition data on an abstract nerve, assuming constant coefficient groups; it is not a general sheaf cohomology theorem for arbitrary geometric covers.

### Examples and field dependence

- A cycle graph has b1=1. Filling a triangle with a 2-simplex kills its H1. 
- A triangulated annulus has (b0,b1,b2)=(1,1,0); a 3x3 periodic triangulation of a torus has (1,2,1).
- The tetrahedron boundary has (1,0,1).
- A six-vertex triangulation of RP^2 has (1,1,1) over F2 and (1,0,0) over F3 and F5. Its ten facets are explicitly included. The finite modular computation establishes those field-dependent ranks for the given complex; identifying its integral torsion requires an integral chain calculation (not performed here). This is a useful control against inferring rational topology from characteristic two alone.
- Disconnected graphs require one additive constant per component, and a wedge of two cycles has two independent H1 classes.

The checker computes kernel bases by modular row reduction and extends the coboundary span to a basis of the cocycle space, retaining complementary representatives of H1. It also checks exactness by a separately constructed spanning forest, returns a concrete oriented nonzero fundamental cycle when exactness fails, and validates triangle defects. Gauge shifts are checked for invariant obstruction values. All simplices, coefficients, orientation conventions and witnesses appear in the raw records. A cochain classified nonclosed still has a cycle obstruction to exactness, but no class in H1 is assigned to it.

## Transfer

- Formal reasoning: train on choosing the appropriate proof witness and distinguishing local compatibility, global gluing and topological invariants.
- Distributed consistency: additive edge offsets admit node potentials precisely when cycle integrals vanish. For partial observations, missing edges can conceal obstructions. This finite graph theorem can inform a separate protocol-specific verification task.
- Mechanistic interpretability: a loop of coordinate changes or local representation alignments can carry nontrivial holonomy. This additive abelian model is a synthetic control only; native nonlinear/noncommutative maps require different compatibility proofs.
- Persistent homology: the increasing simplex skeleta provide an explicit nested filtration. At stage k, only reduced degree-k homology survives, and inclusion into the next stage kills it. This follows from the chain formula and filling one higher dimension. No general persistence implementation is supplied.

## Replay and scope

Run node research/resolution_transfer/mcr09_10/generate.mjs > /tmp/mcr09_10.jsonl 2> /tmp/mcr09_10.json and compare archived JSONL and receipt. Requires Node >=18. The data are raw synthetic records, unpartitioned, Lean-unverified and ineligible for evaluation. Parameter/field variants and closely related complexes must be grouped for train/dev/confirm splits; a modular rank calculation is not a Lean proof. MCR-01–08's 23 prior elementary declarations passed dedicated CI run 47748403903 (10 axiom-free; 13 with standard axioms); the independent general MathCan workflow was still in progress when checked. This tranche uses separate proof candidates for the additive identities. The geometric and chain-complex theorems need a larger Mathlib formalization. 
