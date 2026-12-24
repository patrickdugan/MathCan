# ABS-08: marked evaluation and higher-rank boundary sections

Base 3fcdccc0974a46373f313f3085bf77b27fa30ccb; ABS-06/07 hosted runs 48084031628 and 48087382266 remained queued at preflight. No AGENTS.md tracked in the complete base tree. Continues draft PR #364.

## Definition and determinant

For a positive coprime additive triple a+b=c, set X=a/rad(a), Y=b/rad(b), Z=c/rad(c), M=XYZ. For homogeneous F(A,B)=sum_{i=0}^d f_i A^i B^(d-i), let n=d+1 and signed coefficients g_i=(-1)^(d-i) f_i. Impose X|F(0,1), Y|F(1,0), Z|F(1,-1), equivalently X|g_0, Y|g_{n-1}, Z|sum(g). Use Euclidean squared coefficient norm Q=sum(g_i²). The marked evaluation is E(F)=F(a,b); a separate activity condition requires all three boundary evaluations to be nonzero. The latter is a chosen strengthening, not a necessary property of every useful arithmetic section.

For n>=3 the integral change of coordinates (g_0,g_{n-1},sum(g),g_2,...,g_{n-2}) is unimodular; recover g_1 by subtraction. Thus the exact lattice index and determinant are M. The explicit basis in signed coordinates is X(e_0-e_1), Y(e_{n-1}-e_1), Z e_1, and e_i-e_1 for 2<=i<=n-2. The boundary functionals have coefficient heights one and no denominators. Their moduli and labeled assignments depend on the input; no factorization cost reduction is claimed. Minkowski's cube argument gives an ordinary shortest squared norm <= n*M^(2/n); compare this coarse upper bound, not an exact Hermite constant.

## Marked nonvanishing is too weak in this model

For d>=3, F=A^(d-2) B(A+B) has two unit coefficients, exact boundary zeros, and E(F)>0 on every admissible triple. Its Q is 2. If Z=1 an interior monomial has Q=1 and positive E; if Z>1 no signed unit vector lies in the lattice, so the exact ordinary and marked-nonzero minima are both 2. These statements hold for every positive coprime input, irrespective of the prime exponent distribution. The cheap section is in the universal boundary kernel AB(A+B)*Z[A,B]. It provides no independent bound on the marked height.

## Active boundary obstruction

Require all three boundary evaluations nonzero. Then |g_0|>=X, |g_{n-1}|>=Y, and |sum(g)|>=Z. By Cauchy-Schwarz, Q>=max(X²+Y²,Z²/n).

For each fixed n>=3, consider a=1,c=2^(2^j),b=c-1. Then X=1, Z=c/2, and M=YZ<=c²/2. Consequently Q/(n*M^(2/n)) >= c^(2-4/n)*2^(2/n)/(4*n²), which diverges as j increases. Higher but fixed rank cannot give a uniform active-section bound of the ordinary determinant scale in this metric. This argument needs no squarefreeness hypothesis. It does not exclude growing rank, different constraints, or metrics with independently controlled height comparison.

For X=Y=1 and Z>=2 the first n-1 squared successive minima equal 2: the sum-zero hyperplane has the independent vectors e_i-e_1, while no unit vector meets the sum congruence. To escape that hyperplane the exact smallest squared norm is B_n(Z)=(n-r)q²+r(q+1)², where Z=nq+r, 0<=r<n. Indeed any nonzero sum is a multiple of Z; for fixed sum, transferring a unit from a coordinate to another smaller by at least two strictly decreases squared norm, so balanced coordinates minimize it. B_n(s) is nondecreasing for s>=0, and sign reversal handles negative sums. Thus the last squared successive minimum is B_n(Z)>=2. If Z>=n, the balanced vector also meets all active conditions. This gives an explicit spectrum with n-1 short directions and one growing direction. Six certified squarefree Fermat-product controls from ABS-07 verify the formula through c=2^64. Outside these six cases we do not assume Y=1.

## Exact replay

All 9974 positive unordered coprime triples c<=256, ranks n=4,5,8, chosen for this exploratory task. The replay verifies 29922 basis determinants by fraction-free elimination and 29922 exact marked minima using the proof above. Active minima are computed exactly by enumeration of feasible endpoint coefficients in a candidate norm ball; for fixed endpoints, the nearest nonzero multiple of Z and balanced interior minimize squared norm. The best norm can decrease during enumeration, so pruning never excludes a better vector. A separate recursive exhaustive coefficient enumeration cross-checks 52 cases (23 each at ranks 4 and 5 with c<=12, six at rank 8 with c<=6). All passed locally. All 29922 active minima meet the elementary lower bounds. At each rank 9504 active minima exceed the ordinary/marked minimum; 7034 marked minima equal one. The number exceeding the coarse ordinary cube bound is 4827,4721,3963 at ranks 4,5,8 respectively. Max active squared norms 7298,7114,6878. The largest observed active norm / M is 6562/81 at (10,243,253) in all ranks, dominated by the endpoint constraint Y=81. Eighteen successive-minima controls across six large triples and three ranks. Deterministic row SHA256 in expected.json. Python 3.13.5 compilation and replay passed locally; standard library only. Run from root: python research/absolute_multiplicity/abs08/replay.py. No fitted parameters, population estimate or held-out claim.

## Lean and scope

AbsoluteMultiplicityEvaluation.lean is a candidate for rank-four coordinate recovery, the cheap positive marked section, the general coefficient-list Cauchy inequality, active lower bound, and balancing identity. The full homogeneous polynomial/lattice/determinant and infinite-family proof remains mathematical prose, not a Lean theorem. Lean unavailable locally; fresh hosted audit required. No claim about unpublished Alpöge geometry or independent abc/RH bounds.

## ABS-09: multiplicity jets with explicit quotient

Study the quotient by the universal boundary kernel rather than adding free coefficients. For degree d>=3, the boundary map has kernel AB(A+B)*Z[A,B]_{d-3}; the signed-coordinate change identifies the quotient with a three-dimensional integral lattice. Compute the exact quotient norm (minimum over integral representatives) and compare it with the real quotient metric, including rounding loss, determinant/covolume, and actual marked evaluation dependence on the representative. Then test higher-order boundary jets with explicitly charged multiplicity conditions and quotient kernels. Require a nonvanishing condition on a quotient-invariant evaluation, or explain why it cannot descend. Keep the additive Fermat-product family and cheap-section controls. Avoid treating a choice of representative or a height-dependent rank as an independent height inequality.
