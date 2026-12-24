# ABS-09: boundary quotient norms, exact marked residues and charged jets

Base db3b9dc83be89e99be6d02f6684d47da1f415d14. Exact-head hosted push run 48091962681 completed successfully, covering ABS-01 through ABS-08. Continues draft PR #364. No AGENTS.md tracked in the full base tree.

## First-order quotient and real versus integral norm

Let a,b be positive coprime integers, c=a+b, N=abc, X=a/rad(a), Y=b/rad(b), Z=c/rad(c), M=XYZ, R=N/M. For degree d>=3 let n=d+1, k=d-1=n-2, and let g_i=(-1)^(d-i) f_i denote the signed coefficients of the homogeneous polynomial F. The boundary map sends g to (x,y,s)=(g_0,g_{n-1},sum(g)). It is integrally surjective: assign g_1=s-x-y and other interior coordinates zero. Its kernel is exactly AB(A+B) times the integral homogeneous polynomials of degree d-3. Indeed vanishing at the two coordinate boundary points forces factors A and B; vanishing at (1,-1) forces A+B by monic division. The three factors are relatively prime in Q[A,B] and Gauss's lemma gives integral divisibility. Hence the quotient has rank three. The local congruence sublattice is X Z x Y Z x Z Z in boundary coordinates, where each Z after a factor means the integer ring.

Put t=s-x-y. Over the reals the minimum squared coefficient norm in the fiber is Q_R=x²+y²+t²/k, attained when all interior coordinates equal t/k. In coordinates (x,y,t) the metric is diagonal with determinant 1/k, and the boundary-coordinate change has determinant 1. Thus the quotient real metric covolume is M/sqrt(k); it is not M^(1/n). Over integers write t=kq+r, 0<=r<k. The exact minimum is Q_Z=x²+y²+(k-r)q²+r(q+1)², realized by balanced interior coordinates. One proof of optimality sums the integer inequality z² >= (2q+1)z-q(q+1). The rounding loss is r(k-r)/k, between 0 and k/4, inclusive. Increasing degree only reduces the real cost of the sum direction; the endpoint costs remain.

## Evaluation does descend modulo N, with an exact image and kernel

Adding a boundary-kernel element changes F(a,b) by N H(a,b). The possible H(a,b) span Z: at degree m=d-3, the monomials A^m and B^m give a^m and b^m, which are coprime. (At m=0 use constant 1.) Thus the image of the kernel under evaluation is precisely N Z. Integer evaluation itself cannot descend. Reduction modulo N gives the maximal canonical cyclic residue quotient on which evaluation descends.

The Chinese remainder coordinates of E=F(a,b) are

    E mod a = (-1)^d x b^d mod a
    E mod b = y a^d mod b
    E mod c = s a^d mod c.

The indicated coefficients are units in their respective rings, including the trivial modulus-one case. On the boundary-congruence lattice, evaluation modulo N has exactly the image M Z/N Z, of order R. Its kernel in boundary coordinates is a Z x b Z x c Z. For every target residue T=jM, choose the three boundary coordinates by modular inverses, then any integral fiber representative yields T modulo N. Consequently the class T=M is nonzero (N>M), and every such representative has gcd(E,N)=M. This is stronger than marked nonvanishing, but the least absolute representative of that class is exactly the original excess M: the residue construction alone has encoded the local constraint, not proved a new global bound.

The quotient norm of any prescribed residue class is computable exactly. Enumerate the two endpoint coordinates in the Euclidean norm ball furnished by a centered CRT lift. For each pair take the sum coordinate congruent to s0 modulo c that is nearest to x+y; balanced interior minimizes the integral norm, which is nondecreasing in |t|. The census uses T=M. Pruning by the incumbent upper bound is valid as the endpoint squares are nonnegative lower bounds. The separate small brute-force enumeration searches the entire coefficient norm ball by direct evaluation, not the CRT solver.

For the ABS-07 infinite additive family a=1, c=2^(2^j), b=c-1, we have Z=c/2, X=1 and Y odd, so M=Y*c/2. The target M, and more generally every target j'M with gcd(j',R)=1, forces s=c/2 mod c. Hence |s|>=c/2 and Q_Z>=c²/(4n) by Cauchy-Schwarz. This gives an obstruction even for the quotient-invariant residue nonvanishing with exact local valuations; no assertion for all nonzero residues, arbitrary metrics, or other geometric objects.

## Higher boundary jets and their charged index

Take h>=1. Use the first h ordinary Taylor coefficients (Hasse coefficients, not raw derivatives) at A=0 in F(A,1), B=0 in F(1,B), and B=-1 in F(1,B). For degree d>=3h-1 the map onto Z^(3h) is surjective. The first two blocks prescribe the first and last h coefficients. After subtracting these prescribed terms, the remaining polynomial has factor A^h B^h. To prescribe the third block, one may choose h remaining coefficients with B exponents h through 2h-1; after setting A=1 this is B^h times an arbitrary polynomial of degree <=h-1 in B. Translation B=-1+t is an integral triangular basis change, and multiplication by (-1+t)^h in Z[t]/(t^h) has unit constant and integral inverse. Thus the minimal degree d=3h-1 gives an integer unimodular square jet matrix. At degrees d>=3h the kernel is exactly (AB(A+B))^h times the homogeneous degree d-3h polynomials, by the same monic factor and Gauss argument. Its evaluation image is precisely N^h Z by the coprime monomial argument. At d=3h-1 the kernel is zero; reduction modulo N^h is still defined, but is not required there to remove a kernel.

For p|N with e=v_p(N), assign p to the corresponding boundary; impose on its jet of order j<h the modulus p^max(0,h(e-1)-je). When evaluating, the local chart parameter has valuation e and the homogenizing factor is a unit. The first h terms therefore have valuations >=h(e-1), and the unrecorded terms have valuations >=he. Consequently M^h divides E. The charged jet-lattice index in integral jet coordinates is exactly

    I_h = product_{p|N} p^[sum_{j=0}^{h-1} max(0,h(e-1)-je)].

The index includes M^h from j=0 and can be strictly larger; higher jet coordinates cannot be treated as free. This is an index in the integer jet coordinate lattice, not the covolume in the inherited coefficient metric. It is a sufficient coordinatewise system, not a claim of necessity of each individual jet congruence. Evaluation modulo N^h has image M^h Z/N^h Z: prescribe constants at the three boundary charts using modular inverses modulo a^h,b^h,c^h for any multiple of M^h, set higher jets to zero, and lift by surjectivity. Its order is R^h. This gives no independent inequality between arithmetic height and radical; the modulus and all constraints already depend on the original triple.

## Exact replay

Matched deterministic census c<=256, 9974 positive coprime unordered triples; n=4,5,8. These ranks and the T=M target were selected for this exploratory task. 29922 exact prescribed-residue minima, 89766 CRT congruences, 29922 rounding identities and kernel-perturbation checks, 25 independent full-coefficient brute-force minima; 4806 lifts enumerating all possible M-multiple residues for c<=12. All pass. Maximum integral minima 17251,16130,16130 respectively. The maximum rounding losses for k=2,3,6 are 1/2, 2/3 and 3/2. The higher-jet replay checks four exact integer determinant/inverse computations, and on 162 triples with c<=32 at each h=1,2,3,4 checks 648 kernel instances in total and 1296 charged evaluation/residue instances. Strict I_h>M^h counts per order are 0,51,111,111. Maximum index bit lengths are 8,19,36,58. Python 3.13.5 compilation and standard-library replay passed locally. Row digest and detailed counts in expected.json. Run python research/absolute_multiplicity/abs09/replay.py from the repo root. No fitting or confirmation claim.

## Lean and scope

AbsoluteMultiplicityQuotient.lean supplies the rounding identity, rounding bound, integer square and list lower bounds, the exact evaluation ideal given a Bezout certificate, unit residue cancellation, and divisibility accounting. The arbitrary-degree polynomial factorization, integral jet interpolation, and complete lattice/covolume results have written mathematical proofs; they are not yet end-to-end Lean theorems. Local Lean unavailable, fresh hosted check needed. No independent abc, RH or unpublished absolute shtuka result.

## ABS-10 proposed gate

Move beyond increasing jet order. Compare the full real quotient metric for the higher jet map (J J^T)^(-1) with its integral quotient norm, including binomial-coefficient growth, index and determinant. More importantly, formulate the exact kernel of the single evaluation congruence modulo M^h and compare its index M^h with the sufficient coordinatewise jet index I_h. Audit whether any saving is paid for by input-dependent coefficients, and test the infinite additive family. Then separate height-norm estimates from congruence bookkeeping: a nonzero residue class is specified by the original arithmetic input. Require an independently defined evaluation or slope inequality before advancing any Diophantine claim.
