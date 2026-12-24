# ABS-04: exact adelic heights and the missing independent inequality

Base ab53c05a37deeb940b91dc00c9f250b2a73a311a. Exact-head ABS-01/02/03 workflow 48075379356 succeeded (push workflow 48075365483 also succeeded). Continues PR #364. No AGENTS.md at base. Same exploratory corpus as ABS-03 to enable matched comparisons.

## Projective height

For two rational differences x=A-B, y=A-C, consider P=[1:x:y:y-x]. With |p|_p=1/p and the standard real absolute value, h(P)=sum_v log max(1,|x|_v,|y|_v,|y-x|_v). Let D=lcm of the three reduced denominators. The primitive integer vector (D,Dx,Dy,D(y-x)) has gcd 1. At every finite place p its max norm in primitive coordinates is 1; the unscaled affine coordinates contribute v_p(D)*log p. Thus the finite part is log D and h(P)=log H, where H=max(D,|Dx|,|Dy|,|D(y-x)|). The real part is log(H/D). This is an identity from the rational product formula, not an independent global estimate.

For the reciprocal mark F(n) of ABS-03, D=abc for pairwise coprime positive a,b,c. Therefore h(P)>=log(abc)>=log c. The original heights already enter the denominators, so using this lower bound as a new Diophantine estimate would be circular unless an independent upper bound for the same invariant were supplied.

## Exact denominator formula for the multiplicatively additive moments

J_k(n)=sum_{p|n} e_p/p^k, e_p=v_p(n), k>=1. In the common denominator rad(n)^k, the numerator at p is e_p*(rad(n)/p)^k plus a multiple of p^k. If v_p(e_p)<k, its valuation is exactly v_p(e_p); otherwise the numerator is divisible by p^k. Consequently the reduced denominator is

    D_k(n) = product_{p|n} p^max(0,k-v_p(e_p)).

For pairwise coprime a,b,c, the individual reduced denominators are pairwise coprime; subtracting fractions with coprime denominators preserves their product in lowest terms (including denominator 1). Hence the projective point's denominator is D=D_k(a)D_k(b)D_k(c), dividing R^k, R=rad(abc).

For a positive additive triple, a,b,c<=c, and sum e_p<=floor(log2 c), so each nonnegative slope J_k(n)<=floor(log2 c)/2^k. Every difference has absolute value at most that bound. Therefore

    H <= D*max(1, floor(log2 c)/2^k).

At k=bit_length(floor(log2 c)), all exponents are smaller than p^k and all differences have absolute value <1. Thus the marks recover the exponents by ABS-03 and H=D<=R^k. This does not prove a lower bound on H in terms of c. In particular k depends on c and the estimate is not an abc inequality.

## Structural negative control

Let j>=2, m=2^j-1, and take the coprime triple (1,2^m,3), which does not obey the additive equation. The labeled supports are fixed and depth j recovers all exponents. The three slopes are 0,m/2^j,1/3^j, all in [0,1). Both nontrivial fractions are reduced; hence H=D=6^j. The maximum integer height is m*log 2, while the projective height is j*log 6. Their ratio tends to zero. This proves that no universal positive linear lower bound (even with an additive constant) follows from coprimality, prime supports, adaptive exact recovery and the projective metric alone. The additive equation is an essential additional premise. This family is outside the additive domain and does not settle any lower bound restricted to additive triples.

For the actual additive domain a fixed-depth naive bound fails: (1,3,4) has J_1 slopes 0,1/3,1 and H=3<4. This case loses exponent information.

## Replay and status

Run from root: python research/absolute_multiplicity/abs04/replay.py

Local exact replay: 159482 positive coprime triples, c<=1024, a<=b; 637928 moment height checks and 159482 adaptive depth checks, all pass. At each depth 59320 triples have D<R^k. Real part zero counts: 76211,141021,158629,159482. Depth one has 40 instances H<c and zero instances of H<c with complete recovery; depths two through four have none. This absence is a finite observation, not a theorem. Reciprocal denominator/height checks: 159482, with real part zero in 156994. Eleven non-additive family controls pass. Deterministic row hash in expected.json. Standard library only.

Lean candidate AbsoluteMultiplicityHeight.lean audits integer height bounds, isolated local power removal, modular unit certificates, the explicit counterexample, and the family height identity. The factorization and full adelic argument above are mathematical proofs, not a complete Lean formalization. Local Lean unavailable; new hosted audit pending. No result asserted about the unpublished absolute-shtuka construction.

## ABS-05: equation-sensitive local witness

Rather than continuing to encode exponent data, investigate the Fermat-quotient p-derivation delta_p(n)=(n-n^p)/p. For odd p and pairwise coprime positive a+b=c, its Wronskian W_p=delta_p(a)*b-a*delta_p(b)=ab*(b^(p-1)-a^(p-1))/p has v_p(W_p)=v_p(abc)-1 whenever p divides abc and W_p is nonzero: at p|a or b the difference is a unit, and at p|c use b=-a mod p, factor through b^2-a^2 and apply the odd-prime lifting-the-exponent identity with exponent (p-1)/2. The case p=2 needs a separate witness; a=b=1 is a degenerate zero Wronskian control. This is a candidate local theorem to check in the next gym. Local multiplicity alone is insufficient: W_p varies with p and has rapidly growing real size. Require an independently controlled common global witness or a precise impossibility result for the proposed family. Audit the degree growth against a universal polynomial witness ab(b^2-a^2)=abc(b-a), whose divisibility is elementary and whose size is generally too large for abc. Register prime and height ranges and zero controls before executing. No absolute geometry or RH claim.
