# ABS-03: Exponent-sensitive marked lattices

Starting commit 21af137df3e3b44da7fb3bccfa1bda1ac52fcb81. Exact-head pull-request workflow 48074185816 passed both the ABS-01/02 Python replay and Lean kernel audit. Extends draft PR #364. Original base had no tracked AGENTS.md.

## Multiplicatively additive marks

For n>=1, J_k(n)=sum_{p|n} v_p(n)/p^k, k>=1. This is completely additive under multiplication, by additivity of valuations. It is not an ordinary additive derivation. For pairwise coprime a,b,c, let r,s,t be their radicals, R=r*s*t and mark xi_k=(J_k(a)-J_k(b), J_k(a)-J_k(c)). Then U=R^k xi_{k,1}, V=R^k xi_{k,2} are integers. This belongs to the enlarged radical-power lattice from ABS-02, with r,s,t replaced by r^k,s^k,t^k; the scaled denominator and metric covolume change accordingly. In general n*J_k(n) is rational for k>1. These are weighted logarithmic-derivative moments, not Buium jets or an integral higher derivative.

For p|a, reducing U modulo p^k kills all summands except v_p(a)*(R/p)^k. For p|b use -U and for p|c use -V. Each coefficient (R/p)^k is a unit modulo p^k. Thus given the three labeled prime supports and (U,V), the residues of every exponent modulo p^k are uniquely determined. If all exponents are smaller than the corresponding modulus, they are recovered exactly and the original integers are recovered by multiplication. If xi_k=0, all exponents are divisible by p^k. In particular for positive additive triples a+b=c<=H, choose k>=1 with H<2^(2^k). Every exponent is then smaller than p^k. A zero mark would imply no prime factors, so a=b=c=1, contradicting the equation. The height-dependent nonvanishing theorem holds beyond the census. A universal fixed-depth result for additive triples is not established. For arbitrary coprime triples without the sum relation, (2^(2^k),3^(3^k),5^(5^k)) has J_k=1 on each entry and hence zero mark for every k. This is a negative control, not a counterexample within the additive domain.

## Exact reciprocal-prime-power mark

Define F(n)=sum_{p|n} 1/p^v_p(n), with F(1)=0. Its denominator in lowest terms is exactly n: the numerator over denominator n is sum_{p|n} n/p^v_p(n). For each p|n, precisely its own summand is a unit modulo p and the rest vanish modulo p. Hence the numerator is coprime to n. This applies to n=1 as well (0/1).

For coprime a,b, the reduced denominator of F(a)-F(b) is ab: modulo any p dividing a, the numerator F(a)*a*b - F(b)*b*a reduces to a unit, and likewise modulo p|b. Write x=F(a)-F(b), y=F(a)-F(c). Then den(x)=ab, den(y)=ac, den(y-x)=bc. The gcds of each pair of denominators recover a,b,c. This proves universal nonvanishing and injectivity for positive pairwise coprime additive triples with no supplied prime supports and no height parameter. In fact injectivity holds on all positive pairwise coprime triples, while the triple (1,1,1) is the unique zero there. The mark is explicitly exponent-sensitive and sacrifices complete additivity under multiplication (F(4)=1/4, 2F(2)=1). Denominator information directly encodes the original integer heights. It does not establish a height bound in terms of R, and its real metric need not control its rational denominator. The construction is a mathematical encoding, not a proposed absolute curve or a new Diophantine inequality.

## Exact replay

Run from root: python research/absolute_multiplicity/abs03/replay.py

Exploratory deterministic census of all 159482 positive coprime triples a<=b with c<=1024 (no fitting, no held-out claim). Four depths 1,2,3,4; 893711 exponent residue checks at each depth; exact reconstructions respectively 73122, 139438, 158181, 159482; zero full marks 0 at each depth. First coordinate alone vanished 3,1,1,1 times. Reciprocal mark: 478446 denominator checks and 159482 complete reconstructions using only the two rational coordinates. All passed locally. Four fixed-depth zero controls outside the additive domain and one failure of multiplicative additivity of F passed. Max scaled denominator bit lengths R^k: 28,56,84,112. Max of the three reduced reciprocal denominators: 20 bits. These are different quantities (common ambient scale vs reduced coordinate denominator); no claim of a storage or compression gain. The exact row hash and metrics are in expected.json.

## Lean

AbsoluteMultiplicityMark.lean gives modular cancellation, bounded exponent uniqueness, isolated unit certificates, reduced difference numerator unit certificates, merging coprime moduli and gcd recovery. Full factorization/decomposition, rational reduction and arbitrary finite sums are proved in the mathematical argument above, but are not all formalized in Lean. Local Lean unavailable. New hosted Lean audit required. Prior ABS-01/02 exact-head checks passed.

## ABS-04 gate

Try to retain multiplicatively additive marked structure in a metric that accounts for finite places as well as the real place. Explicitly audit the product formula: rational denominators contribute their full heights, and counting these as an independent norm estimate would be circular. Require an upper bound on a genuinely new invariant in terms of radicals and epsilon, with all exponent-dependent input and assumptions exposed, before claiming any Diophantine gain. Keep the reciprocal mark as an exact reconstruction baseline and the radical-only lattice as an exponent-loss control. No connection to any unpublished absolute geometry is asserted.
