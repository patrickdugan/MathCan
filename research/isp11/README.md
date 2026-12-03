# ISP-11: periodically balanced uniform Reach

This is a continuation of [ISP-09](https://github.com/patrickdugan/MathCan/tree/23da77d66ad044f4321b5f70d9815cb163973d7f/research/isp09)
and the [pinned ISP manuscript](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex).
All theorems below concern the explicit finite d=3 family of ISP-09. They are
written analytic proofs. The Python oracle verifies exact sparse-vector witnesses
and arithmetic; it does not kernel-check the analytic norm or Mahler arguments.

## 1. Balance the periodic chain

Use Q=3D, D=8m^2+2, tau=1/(2m), epsilon=tau^2/(1+90m^3), and the
basis F of ISP-09. In that basis S is the shift N with successive weights
1/2, 1/2, g, repeated (with the final outgoing edge omitted), where

    g = 4 tau epsilon = 1/[2m^3(1+90m^3)].

Let c=(1+90m^3)^(1/3), lambda=1/(2mc)=(g/4)^(1/3), and let D0 be
diagonal with repeated entries 1, mc, m^2 c^2. Then
N=lambda D0 J D0^-1 for the unit nilpotent shift J. Thus S=lambda H J H^-1
where H=F D0. We have 4m <= c <= 5m.

Recall F=I+N1+N2 and F^-1=I-N1+N1^2-N2, with N1 changing internal
index by +1 and slot by -1, and N2 changing them by +2 and -2.
ISP-09 bounds ||N1||<=2m and ||N2||<=2m^2. In N1 D0 only the
first two internal input coordinates survive, while in N2 D0 only
the first survives. Hence

    ||H|| <= 25m^4 + 10m^3 + 2m^2 <= P := 37m^4.
    ||H^-1|| <= 1+2m/(mc)+6m^2/(m^2 c^2) <= 15/8 <= M := 2.
    C := P M = 74m^4.

For the inverse, the range of N1 has internal index at least one and
the range of N1^2-N2 has internal index two. Both H and H^-1 have
upper bandwidth four in flattened slot order.

For each k>=2 the operator U_k=S^k/(C lambda^k)=H J^k H^-1/C
belongs to the unit ball of S^2 C[S]. Normalization is allowed because
the manuscript imposes operator norm, rather than coefficient magnitude.

## 2. A short quantitative convolution lemma

Let complex sequences a,b of length at least 13 have entries of modulus <=1.
Assume each has a coefficient of modulus >=h in indices 0..6, where 0<h<=1.
Write c_l=sum_(j=0)^l a_j b_(l-j). Then

    max_(0<=l<=12) |c_l| >= 2^(-206) h^14.

Proof: choose r=h/2^16. Put A(z)=sum_(j=0)^6 a_j r^j z^j and define
B similarly. For a nonzero polynomial P of degree at most six its
Mahler measure M(P) equals the modulus of the leading coefficient times
the product of max(1,|root|) over its roots. The coefficient l1 norm is
<=2^6 M(P), by expanding the root factors; each coefficient is bounded
by this same number. Also M(P)<=max_(|z|=1)|P(z)|, by the circle mean
of log|P| (the mean for a linear factor is log max(1,|root|), with
unit-circle roots obtained by continuity). Measure is multiplicative.

Both M(A), M(B) are >= h r^6 / 2^6. The coefficient l1 norm of the
scaled tail from indices 7..12 is at most r^7/(1-r)<=2r^7. Its ratio
to the corresponding measure is <=2^7 r/h=2^-9. The total weighted
coefficient l1 norm of the cross and tail-tail products, even before
truncating them, is <= (2*2^6*2^-9+2^-18) M(A)M(B)
< M(A)M(B)/2. The low-low product has degree at most 12 and supremum
at least M(A)M(B). Subtract the error in the degree<=12 truncation.
It follows that sum_(l<=12)|c_l|r^l >= M(A)M(B)/2.
Since sum_(l>=0)r^l<=2, the maximum unweighted coefficient is at least
M(A)M(B)/4 >= h^2 r^12/2^14 = 2^-206 h^14, as claimed.

## 3. Uniform Reach

Take any admissible v,w with norms <=2, first-slot source and last-slot
target norms each >=1/(2 sqrt(2)). Define

    a = H^-1 v/(2M),
    b = reverse(conjugate(H* w))/(2P).

Both sequences have norm <=1. Projection of v onto its first physical slot
uses only the first seven coordinates of H^-1 v, since H has upper bandwidth
four. Likewise the last physical slot of w=(H^-1)* H* w depends only on
the last seven coordinates of H* w. In each case at least one normalized
coordinate in indices 0..6 is >= 1/(4 sqrt(14) C) >= h=1/(16C).

For k=Q-1-l, the inner product of U_k v with w is exactly 4 c_l by the
linear-in-first-variable convention. The convolution lemma supplies one
degree k in [Q-13,Q-1] with |<U_k v,w>| >= 2^-204 h^14.
A unit complex phase rotates it to the positive real axis. Every degree
in this window is >=2, since Q>=30. The resulting operator is in I1(S),
so a valid uniform Reach constant is

    mu = 2^-204 (16 C)^(-14).

Put b=bit_length(16C); the simpler dyadic lower bound is 2^(-(14b+204)).
This is polynomial in m (up to dyadic rounding), unlike the ISP-09
bound that used the full Krylov basis. The original theorem's arbitrary
d and recursive-tower margin remain outside this result.

## 4. Exact rational witnesses

The preceding U_k uses an algebraic scale. For replay, choose the rational
beta=1/(8m^2), so 4/5 <= lambda/beta <=1. Write k=3q+s, 0<=s<=2,
and p=g/4. Define

    V_k = S^k/(C p^q beta^s) = (lambda/beta)^s U_k.

Then ||V_k||<=1 and its pairing magnitude is at least 16/25 of U_k's.
A phase from {+1,-1,+i,-i} makes the real part at least the magnitude
divided by sqrt(2). Since (16/25)/sqrt(2)>1/4, this proves the rational
phase lower bound 2^(-(14b+206)).

The coefficient is represented symbolically by q,s,p,beta,C and phase.
There is no need to form p^q. Every contiguous complete three-edge cycle
in the F coordinates has product p; after division only s residual
weights remain. The relevant 13 powers use at most the first 13
coordinates of F^-1 v and the last 13 of F* w. Those depend on at most
17 original coordinates at each boundary.

For j<D-1 the ISP-09 prefix coefficients have the exact formulas
a_j=-m+i(j mod 2)/2 and
b_j=m^2-(j+(j mod 2))/8-i m(j mod 2)/2; both vanish at the final prefix.
These follow from h1 and sum of squares of the multipliers.
The implementation uses these closed formulas and Gaussian rationals.
The verifier independently applies the sparse columns of F to recover the
physical output and its pairing. It verifies vector norm and a positive
lower margin, with the universal operator bound supplied by the proof.
The 128-bit input and 256-coordinate caps are engineering limits on the
verifier, not hypotheses of the mathematical theorem. All arithmetic
remains exact, and the block dimension is never used for allocation.

A sharp witness-window control takes v=F e6/m^2 and
w=(F^-1)* e_(Q-7)/m^2. Each has boundary component of modulus one,
and squared norm 1+1/m^2+5/(4m^4)<=13/4<4. Then F^-1 v and F* w
have one nonzero coordinate each. All degrees larger than Q-13 have
zero pairing, while degree Q-13 gives a nonzero pairing. This shows the
13-power window cannot be shortened at its lower end for all admissible
pairs in this single-power construction.

## Replay and scope

    python -m unittest research.isp11.test_normalized -v
    timeout 25s python -m research.isp11.run --output /tmp/isp11.json

The bounded run tests nine basis pairs, one delayed pair and eight
seeded sparse random pairs at each of six m values. These are development
fixtures, not samples of the worst-case uniform margin. Exact sparse
replay never allocates a Q-dimensional vector or matrix. A separate
small m=1 regression compares to repeated application of ISP-09's
original floating-point operator.

The improvements use the operator-norm budget; the actual unnormalized
polynomial coefficients can still be enormous. Nothing here establishes
a benefit for a neural checkpoint. A stable structured realization is an
algorithmic proposal for subsequent recurrent-model experiments.
