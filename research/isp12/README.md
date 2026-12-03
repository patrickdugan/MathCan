# ISP-12: sharpen the uniform convolution constant and prove exponent optimality

Stacks on [ISP-11](https://github.com/patrickdugan/MathCan/tree/ecff6b9a695ac17fd44df322cfc1da37e82931c2/research/isp11).
The analytic arguments below are written mathematics, with exact rational
replay of their numerical constants and explicit extremal family. They are
not Lean kernel proofs of the Mahler-measure or operator-norm arguments.

## General convolution theorem

Let a,b have at least 13 entries, each of modulus at most one, with
some entry of modulus at least h among indices 0..6 in each sequence,
0<h<=1. Put c_l=sum_(j=0)^l a_j b_(l-j). Then

    max_(0<=l<=12) |c_l| >= h^14/(14*68^12) >= 2^-77 h^14.

Proof: let r=h/68, A=sum_(j=0)^6 a_j r^j z^j, and B analogously.
Write T_A=sum_(j=7)^12 a_j r^j z^j, T_B analogously. For a nonzero
polynomial P of degree at most six, let M(P) denote the Mahler measure.
Its coefficient at index j has modulus at most binom(6,j) M(P), by
expansion of the root factors, and the sum of squared coefficient
moduli is at most binom(12,6) M(P)^2=924 M(P)^2 (Vandermonde identity).
In particular its coefficient l2 norm is <31 M(P).

Since binom(6,j) <=68^(6-j), a coefficient of magnitude >=h r^j
gives M(A)>=h r^6; similarly for B. The l1 norm of T_A is bounded
by r^7/(1-r), so ||T_A||_1/M(A)<=r/[h(1-r)]<=1/67; likewise T_B.

For a polynomial P, its Mahler measure is multiplicative, and
M(P)<=||P||_2 in coefficient l2 norm. Indeed the circle mean of
log|P| equals log M(P) by the linear-factor formula and continuity,
then Jensen's inequality followed by Parseval gives the bound.
For polynomials X,Y, coefficient convolution satisfies
||XY||_2<=||X||_2||Y||_1 by the triangle inequality applied to shifts.
The l2 norm of the difference between the degree<=12 truncation of
(A+T_A)(B+T_B) and AB is therefore at most

    (62/67+1/67^2) M(A)M(B).

The truncation is contractive in coefficient l2 norm, and AB itself has
degree at most 12. Consequently

    ||(c_l r^l)_(l=0)^12||_2
      >= (1-62/67-1/67^2) M(A)M(B).

On the other hand this weighted norm is at most
max |c_l| * sum_(l>=0) r^l <= max |c_l|/(1-r).
Since (1-1/68)(1-62/67-1/67^2)=167/2278>1/14, we get the first
claimed bound. The exact integer comparison 14*68^12<=2^77 gives
the second. This improves the previous constant 2^-206 by 129 bits.

## Sharp exponent

For 0<t<=1/2 define

    A_t=(z-t) sum_(j=0)^6 (-t)^j z^(6-j)
    B_t=(z+t) sum_(j=0)^6 t^j z^(6-j).

Because the two factors can be rearranged to z^7-t^7 and z^7+t^7,
their product is z^14-t^14. Divide both polynomials by two and use
their coefficient vectors, padded to length 13. Each degree-six
coefficient has magnitude t, and each squared l2 norm is at most
(1+4 sum_(j=1)^6 t^(2j)+t^14)/4<1.
The maximum product coefficient of degrees 0..12 is t^14/4.
Thus for any p<14, the ratio of that maximum to t^p tends to zero.
This rules out an improved exponent for the general lemma, even under
unit-l2 constraints. It does not establish that the special ISP boundary
family attains this exponent; its extra geometry may permit a better bound.

## Consequence for the ISP-11 family

Use the already proved ISP-11 condition ceiling C=74m^4, h=1/(16C),
and b=bit_length(16C). The normalized operator pairing is 4c_l,
so the algebraic-phase uniform margin is at least

    2^-75 (16C)^-14 >= 2^(-(14b+75)).

The rational normalization and four rational phases of ISP-11 lose
at most factor four, giving a rational witness margin

    2^(-(14b+77)).

The degree window is unchanged: [Q-13,Q-1]. Polynomial coefficients
are still represented symbolically; the bound is on the pairing of a
norm-bounded operator, not on the cost of its unnormalized coefficient.
Both bounds retain the explicit d=3 scope.

## Replay

    python -m unittest research.isp12.test_sharp -v
    timeout 25s python -m research.isp12.run --output /tmp/isp12.json

The runner replays eight rational sharpness controls and the 108
public ISP-11 sparse pairs against the new threshold. The latter are
reused development fixtures, not fresh independent tests of worst-case
operator performance. The analytic proof remains the universal evidence.
The arithmetic and exact-vector replay are separate. The run uses a
1 GiB address-space cap and 20 CPU-second cap, no dense matrices,
and no full state vector. No model checkpoint is evaluated.
