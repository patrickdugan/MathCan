# ABS-06: rational witnesses and the projective-height obstruction

Base 52861fefc9e3679f7aa1d8fcb7e0b377bd406913; ABS-01 through ABS-05 hosted push workflow 48078114173 succeeded. Continues draft PR #364. Base recursive Git tree has no tracked AGENTS.md.

## Explicit rational family

Let a,b be positive coprime integers, c=a+b, N=abc, G=a²+ab+b². For any prime dividing a, b, or c, respectively, G reduces to b², a², or a² modulo that prime. The other entry is a unit by coprimality. Thus gcd(N,G)=1. The nonzero rational witness W_m=N/G^m for any nonnegative integer m has signed valuation v_p(W_m)=v_p(N) for every p|N, stronger than the required v_p(N)-1. The poles are at the disjoint primes dividing G, with v_p(W_m)=-m*v_p(G). The reduced numerator is always N.

The identity cG-3N=c(a-b)² yields W_1<=c/3. The identity G²-cN=a^4+a^3*b+a²*b²+a*b³+b^4>=0 yields W_2<=1/c. Since G>=1 the same upper bound holds for all m>=2. The real component can shrink indefinitely with m.

But with the standard normalization |p|_p=p^(-1), the projective multiplicative height H([1:W_m])=max(N,G^m)>=N. The finite contribution to logarithmic height is m*log G and the archimedean contribution is log max(1,W_m). The full signed product formula is W_m*(G^m/N)=1. Small real value is paid for by finite-place poles. Since the numerator and denominator are coprime, the primitive height cannot be reduced by cancellation.

## Fixed rational-function no-go

Let W=F(A,B)/G(A,B) be a nonzero fixed rational function with integer polynomials F,G coprime in Q[A,B] and G(a,b) nonzero for every positive coprime integer pair. Suppose for one fixed prime p and every such pair with p|ab(a+b), the signed valuation of W is at least v_p(ab(a+b))-1 (zero W is permitted with infinite valuation). Then AB(A+B)|F, and none of these three irreducible factors divides G.

Proof: integer G(a,b) has nonnegative p-adic valuation. Thus v_p(F(a,b)) >= v_p(ab(a+b))-1 whenever F(a,b) is nonzero; divisibility also holds when F(a,b)=0. Apply the ABS-05 polynomial theorem. Coprimality of F,G in Q[A,B] excludes those factors from G.

Stronger height consequence: write d=max(deg F,deg G), so d>=3. There is a positive integer slope q at which the leading homogeneous forms of both polynomials do not vanish at (1,q). Introduce K=B-qA, an invertible polynomial coordinate change. F(A,qA+K),G(A,qA+K) remain coprime in Q[K,A], and hence in Q(K)[A] by localization. The univariate Bezout identity over Q(K) can be cleared of rational-function and rational-number denominators, giving U F(A,qA+K)+V G(A,qA+K)=C(K), with U,V in Z[K,A] and nonzero C in Z[K]. Choose a positive integer k with C(k)!=0. For integer n congruent to 1 modulo k, (a,b)=(n,qn+k) is positive coprime. The gcd of the evaluated numerator and denominator divides |C(k)|. Their maximum absolute value grows as a positive constant times n^d by the leading-form choice. Thus H([1:W(n,qn+k)]) is bounded below by a positive constant times c^d along this infinite sequence (c=(q+1)n+k). There is no uniform O(c^(3-eta)) projective-height bound for any eta>0 in this class.

This is a statement about fixed rational functions in two coordinates with everywhere-defined denominator on the admissible integer domain. It does not exclude rational functions of additional arithmetic variables, varying degree, adelic vector-valued sections or absolute geometry. It also does not bound every possible height notion; the height here is the standard primitive projective height on P^1(Q).

## Exact replay

Preselected matched ABS-05 domain: all 9974 positive coprime unordered triples with c<=256. Four arms m=0,1,2,3. Standard-library Python, no external data or fitting. Local replay passes 9974 coprimality checks, 19948 real bound checks, 197548 target-prime checks, 78764 pole-exponent checks (including m=0 controls) and 39896 exact product-formula and height checks. All three cancellation mutants are rejected: dividing N by a, b or c can lose required multiplicity. The denominator a-b vanishes at (1,1) and is excluded by the theorem's domain assumption. All 9974 witnesses in each of arms m=2,3 have real value <1. Their maximum projective height bit lengths are 32 and 48 respectively, versus 22 for m=0,1. Receipt includes row digest. Run from root: python research/absolute_multiplicity/abs06/replay.py. py_compile and local execution passed. Lean unavailable locally; fresh hosted kernel gate required.

## Formalization scope

AbsoluteMultiplicityRational.lean proves denominator unit identities from an explicit Bezout certificate, merges units, lifts to powers, proves the two real inequalities, and certifies the bounded common-divisor step. The arbitrary rational-function and specialization argument above is a mathematical proof, not yet a complete Lean theorem.

## ABS-07 proposed gate

Avoid another change of scalar representation alone. Study a rank-two adelic vector witness in which the local multiplicity constraints and a global slope bound are genuinely independent. First use a split direct sum of scalar rational sections as a negative control: check whether the min of the local valuations over components forces every component to pay the scalar numerator/height cost. Then introduce prime-dependent local linear functionals and write the determinant and covolume of the resulting integral lattice explicitly. Charge all local functionals, their denominators, and any input-dependent twisting. Require a nonvanishing and height proof with the additive equation used in an essential step. No connection with unpublished Alpöge definitions is claimed, and no independent abc or RH inequality is established.
