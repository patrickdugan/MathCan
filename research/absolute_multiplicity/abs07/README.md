# ABS-07: rank-two sections and the nondegenerate shortest-vector obstruction

Base 13b776772040b510e51270d943218ef692bbc189. At the start of this task ABS-06 push run 48084031628 was queued. Continues draft PR #364; recursive base Git tree has no tracked AGENTS.md.

## Local constraints and exact covolume

For a positive coprime pair a,b and c=a+b, let X=a/rad(a), Y=b/rad(b), Z=c/rad(c), M=XYZ. The three excess factors are pairwise coprime. For each p dividing abc, the local condition p^(v_p(abc)-1) divides one of u,v,u+v, according to which of a,b,c is divisible by p. Thus the rank-two integral lattice is

    L={(u,v): X|u, Y|v, Z|(u+v)}.

The functionals have integral coefficients (1,0), (0,1), (1,1); they have no denominator or growing coefficient cost. Their assignments and moduli are input-dependent, supplied by the labeled excess factors. No factoring or encoding complexity gain is claimed.

A basis is (X,Y*k), (0,Y*Z), where Y*k=-X mod Z (k=0 if Z=1). Every member has u=X*i and v=Y*j, and the final constraint implies j=k*i mod Z. The coordinate covolume is M; the metric Q(u,v)=u²+v²+(u+v)² has Gram matrix [[2,1],[1,2]], so metric covolume is sqrt(3)*M. Gauss reduction and the Gram determinant identity give lambda_1² <= 2M in Q. By contrast the split direct sum requiring every coordinate to retain every prime multiplicity is M*Z² (here Z² denotes the integer coordinate plane); its shortest squared length is 2M².

There is an exact equivalent description using the distinguished primitive mark z=(a,b):

    (u,v) in L iff M | det(z,(u,v)) = a*v-b*u.

At primes of X, reduce the determinant modulo X and cancel the unit b; at primes of Y cancel the unit a. At Z use det=a*(u+v)-(a+b)*u and cancel the unit a. Pairwise coprimality merges the divisibility conditions. In particular if det=0 then a Bezout identity for a,b shows w is an integer multiple of z. If det!=0, the Gram identity gives Q(z)Q(w) >= 3M². This lattice records the projective ratio only modulo M. A nonzero short section need not be parallel to the original primitive equation, or give any upper bound on its height.

## Unbounded gap when requiring a nondegenerate section

Call a section nondegenerate if u*v*(u+v)!=0, primitive if gcd(u,v)=1. The short-vector theorem does not guarantee nondegeneracy. For every such section in L, |u+v|>=Z, so

    2Q(u,v)=3(u+v)²+(u-v)² >= 3Z².

Consider the actual positive coprime additive family a=1, c=2^(2^j), b=c-1, j>=1. Here X=1, Z=c/2, Y=b/rad(b). By the Fermat-number factorization b=product_{i=0}^{j-1}(2^(2^i)+1), the factors are pairwise coprime (each subsequent factor is 2 plus the product of its predecessors). Hence rad(b)>=3^j. No assertion that all Fermat numbers are prime or squarefree is required. For every nondegenerate w in this family's lattice,

    Q(w)/(2M) >= 3Z/(4Y)
               = 3*c*rad(b)/(8*(c-1))
               >= 3*rad(b)/8.

This diverges. Thus there is no uniform constant C bounding the squared norm of a nondegenerate section by C*M in this family of rank-two lattices with the specified metric. This obstruction holds even with the additive equation, without imposing primitivity, and without requiring the section to recover the original ratio. It does not rule out altered metrics, higher ranks, other local conditions, or richer arithmetic geometry. Any input-dependent metric must account for its effect on covolume and global height comparisons.

For six explicit controls j=1..6 the factors of b are distinct known primes (3,5,17,257,65537,641,6700417 as applicable; all checked by trial division). Hence Y=1. For these controls the ordinary minimum is Q=2 on (1,-1), and the exact nondegenerate minimum is 3Z²/2 attained on (Z/2,Z/2). For Z=2 this is primitive; for Z>=4, (Z/2-1,Z/2+1) is primitive and has norm 3Z²/2+2. This is also the primitive minimum: for |u+v|=Z, primitivity forces both coordinates odd and |u-v|>=2, and for |u+v|>=2Z the lower bound is already larger. These finite controls illustrate the general proof, which does not assume the later Fermat factors are squarefree.

## Exact replay

Matched exploratory census: every positive coprime a<=b with c<=256 (9974 triples). This range, metric and three minima were selected for this task; no fitted or held-out claim. Exact basis determinant checks 9974; membership vs cross-product congruence checks 488726 (49 signed pairs per triple); Hermite and Gram checks 9974; independently enumerated minima 29922 (ordinary, nondegenerate, primitive nondegenerate). All passed locally. The enumeration uses a certified upper bound from short reduced-basis combinations and the original primitive mark, and includes all congruence-feasible points in the resulting box; Q>=max(u²,v²).

The ordinary minimum beats the split control in 7008 triples. Every minimizer lies on a degenerate line in 9917 triples. Nondegenerate minimum exceeds 2M in 9910 cases, primitive nondegenerate minimum exceeds it in 9917 cases. The original equation attains the primitive nondegenerate minimum (including ties) in only 2 cases. There are 595 distinct labeled excess patterns, 299 shared by multiple triples. The largest observed ratio of nondegenerate minimum to 2M is 96 at (1,255,256). These counts are descriptive of the finite domain. Six explicit additive controls extend to c=2^64. Local Python 3.13.5 replay and py_compile passed. Row digest and exact counts are in expected.json. Run: python research/absolute_multiplicity/abs07/replay.py.

## Lean scope

AbsoluteMultiplicityVector.lean supplies certificate lemmas for the Gram identity, basis determinant, local conditions, unit cancellation, parallel multiples and nondegenerate lower bound. The entire lattice reduction, factorization and infinite-family theorem is not yet formalized in Lean. Lean is unavailable locally; hosted audit pending.

## ABS-08 proposed gate

Study what changes when the local functionals are imposed on a higher-dimensional space of auxiliary sections and nonvanishing is required on the marked equation. Before proposing a new metric, state the exact determinant, dimension, allowed forbidden subspaces, coefficient heights, and how a section evaluates on the input. For a rank-d lattice compare the full first minimum with the least nonzero evaluation and the successive minima. Use the additive Fermat-product family above as a mandatory stress test for any uniform bound; also compare split and unmarked lattices. A determinant alone is not an evaluation bound, and any new metric needs an independently proved height comparison. Do not identify this model with unpublished Alpöge geometry or claim an abc/RH estimate.
