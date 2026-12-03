# ISP-09: structured Split and an explicit uniform Reach bound

Stacks on ISP-08 (#316), with the same d=3 old block t=J3/2 and the same
alternating multiplier family of the [pinned paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex).
This work chooses a smaller carry perturbation and uses a different normalization
for Split. The conclusions below concern this explicit family, not a general
d-dimensional tower. Norm estimates and uniform Reach are written proofs.
Numerical vector tests are separate diagnostics.

## Matrix-free similarity

Let m>=1, tau=1/(2m), D=8m^2+2 and Q=3D. Multipliers are -1, followed by
4m^2 alternating pairs (+i tau,-i tau), then +1. Their generating product is
(1-z^2)(1+tau^2 z^2)^(4m^2) = 1 mod z^3. Put x=t in every slot and
y=diag(u_j)t+tau H, where H advances one slot, dropping the final slot.

Let h1(j)=sum_(k<=j) u_k and h2(j)=sum_(a<=b<=j) u_a u_b. Put
a_j=h1(j)/(2 tau), b_j=h2(j)/(4 tau^2). For internal index i=0,1,2,
the normalized paper basis f_(i,j)=2^i tau^(-j) x^i y^j e_(0,0)
has coordinates e_(i,j)+a_(j-1)e_(i+1,j-1)+b_(j-2)e_(i+2,j-2),
omitting out-of-range terms. This follows by enumerating zero, one or two
internal stays among j applications of y; three stays vanish.

The basis map F=I+N1+N2 has N1 increasing the internal index by one and
decreasing the slot by one, and N2 increasing the internal index by two
and decreasing the slot by two. Thus F^-1=I-N1+N1^2-N2. No dense inverse is
required. For prefixes before the last endpoint, |h1|<=1+tau and
|sum u_k^2|<=1; the complete prefix also satisfies these inequalities.
Since h2=(h1^2+sum u_k^2)/2, |a_j|<=2m and |b_j|<=2m^2. Weighted shifts
give ||F||<=1+2m+2m^2<=5m^2 and
||F^-1||<=1+2m+4m^2+2m^2<=9m^2.

The carry sends f_(2,j) to 4 tau f_(0,j+1) and kills the remaining basis
vectors. Hence R=F(4 tau H E02)F^-1, ||R||<=90m^3. Set
epsilon=tau^2/(1+90m^3). Then S=x+epsilon R is a contraction with
||S-x||<=tau^2, ||S||<=1/2+tau^2. In the f basis S is a single weighted
nilpotent chain, with within-slot weight 1/2 and carry weight 4 tau epsilon.
The paper's identity S^3=epsilon y follows from the chain basis (or the
defining g basis). Application of F, its inverse, R, y and S each takes
O(D) time and space.

## Sharper Split bound

For boundary scalars alpha+, alpha- in the closed unit disk, write
s=alpha++alpha-, d=alpha+-alpha-. The desired C has 4 alpha- t^2 in
the first slot and 4 alpha+ t^2 in the last. Set
G0=2(s y^2+d S y). At the endpoints its diagonal terms from y^2 and xy
agree exactly with C. It belongs to S^2 C[S], since y=S^3/epsilon.

Expand y^2=diag(u^2)t^2+tau(H U+U H)t+tau^2 H^2 with U=diag(u);
xy=U t^2+tau Ht. The interior diagonal error is bounded by
tau+tau^2, using ||t^2||=1/4, |s|,|d|<=2, |u|<=tau.
The one-slot shift error has norm bounded by
tau max_j |s(u_j+u_(j-1))+d|. Adjacent interior multipliers cancel;
at the two ends the magnitude of the sum is sqrt(1+tau^2).
The parallelogram identity gives |s|^2+|d|^2<=4, and Cauchy-Schwarz gives
max |s(u_j+u_(j-1))+d| <= 2 sqrt(2+tau^2) <=3.
The two-slot shift error is bounded by 4 tau^2. Finally the carry term
2d epsilon R y has norm at most 4 tau^2(1/2+tau), since ||y||<=1/2+tau.
Adding gives delta0=4 tau+7 tau^2+4 tau^3.

Normalize G=G0/(1+delta0). Since ||C||<=1, ||G||<=1 and
||G-C||<=2 delta0/(1+delta0). This is a uniform analytic upper bound,
not an estimated operator norm. It decreases strictly with m.
For strict tolerance 1, 1/2, 1/10 the first integers satisfying the
bound are 3, 7, 39, respectively, with Q=222,1182,36510.
The older sufficient bound 48/m used m=49,97,481. Neither bound is a
lower bound on achievable error.

## Quantitative uniform Reach for this family

This is a bound for all admissible v,w in the finite Reach lemma, not just
the distinguished seed. It is deliberately conservative. Let
K=[e,Se,...,S^(Q-1)e], e=e_(0,0), so S=K J K^-1 with J the unit weighted
nilpotent shift. From the chain, K=F diag(p_k), with p_k cumulative
positive products of the chain weights. The minimum product is
2^(-2D) [2m^3(1+90m^3)]^(-(D-1)). Since S is a contraction,
||K||<=sqrt(Q)<=Q, and ||K^-1||<=9m^2 / min p_k.
Choose the integer B from uniform_reach() so that both norms are <=2^B.
The bit_length terms bound each factor by a power of two without
materializing the huge rational product.

For admissible v,w, ||v||,||w||<=2 and the first slot of v and last
slot of w have norm >=1/(2 sqrt(2)). Put a=K^-1 v and b the reversed
complex conjugate coordinates of K* w. Every coordinate is <=M=2^(B+1)
in modulus. Projection of K onto the first physical slot depends only
on its first nine columns. The last physical slot maps under K^-1
into the last nine coordinates (F^-1 moves at most two slots left).
It follows that each of a,b has a coordinate of modulus >=
1/(2 sqrt(2) sqrt(9) 2^B) among its first nine entries. In particular
each has such a coordinate >=h=2^(-B-4).

For k=Q-1-l, the pairing <S^k v,w> equals the coefficient of z^l
in the product of the coordinate polynomials of a and b. For l<=16,
one can truncate each coordinate polynomial to degree 16. Call the
truncations A,Bpoly, and set rho=2^(-4B-49).

For a polynomial P of degree at most 16, its Mahler measure (product
of the absolute leading coefficient and max(1,|root|) over its roots)
bounds each coefficient in modulus by 2^16 M(P): expand the root
factorization and apply the triangle inequality. The measure is
multiplicative and at most the maximum modulus on the unit circle
(by the circle mean of log|P|, obtained for each linear root factor;
unit-circle roots follow by continuity). Apply this to A(rho z) and
Bpoly(rho z). Each has a coefficient of magnitude >=h rho^8.
The maximum modulus of their product is therefore >=
L=h^2 rho^16 / 2^32.

On |z|=rho the terms of degree >=17 have combined absolute value
<= 2*17*M^2*rho^17 <=64 M^2 rho^17 <= L/2 by the chosen rho.
The polynomial of terms of degree <=16 has maximum modulus >= L/2
and is bounded above by twice its largest coefficient modulus.
So some pairing of degree k in [Q-17,Q-1] has modulus >=L/4 =
2^(-(66B+826)). Since Q>=30, k>=2. Rotate S^k by a unit scalar
to make the pairing real positive. This operator belongs to the
unit ball of S^2 C[S], giving the uniform Reach lower bound.

The exponent is represented symbolically in the receipt. This bound
can be extremely small, and it gives no practical floating-point
guarantee. It supplies a quantitative bound for the d=3 family only,
with the classical polynomial-measure inequality used in the written
argument. No Lean formalization of this analytic argument is claimed.

## Replay

Run from MathCan root:

    python -m unittest research.isp09.test_structured -v
    timeout 25s python -m research.isp09.run --output /tmp/isp09.json

The runner uses a 1 GiB address-space and 20 CPU-second cap. Its public
27-vector diagnostic samples three tolerances, three vectors and three
boundary pairs. The maximum sampled error is not an operator norm
certificate. All parameter arithmetic uses Fraction. Vector replay
uses Python complex floating point. Local execution: all four focused
tests passed; 27 replays in 0.55 s, peak RSS about 105 MiB, with zero
dense matrices. No checkpoint or inference experiment ran.
