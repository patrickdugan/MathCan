# ABS-02: Radical quotient lattice and lost multiplicity

Base ABS-01: be9cf0e3258765623a3fbd5049718d24075fefb5. Original repository base 8664c6bac3ddbd96582542653f3833b3477f8422 had no tracked AGENTS.md. This extends PR #364. ABS-01 hosted exact replay succeeded, but Lean failed on the obsolete identifier add_right_neg (run 48065196915, job 147473304597); this revision replaces that simp lemma with simpa. Fresh hosted checks required.

## Exact construction

For positive coprime a+b=c, put r=rad(a), s=rad(b), t=rad(c), R=r*s*t. The radicals are pairwise coprime. The auxiliary integers x=(a/r)*alpha, y=(b/s)*beta, z=(c/t)*gamma retain local divisibility by the repeated prime factors. Quotient by common normalized slope and scale:
 
    U=R*(x/a-y/b)=s*t*alpha-r*t*beta
    V=R*(x/a-z/c)=s*t*alpha-r*s*gamma.

The image is exactly the lattice of integer pairs satisfying t|U, s|V, r|(U-V). Indeed choose alpha congruent to U*(s*t)^(-1) modulo r (take alpha=0 for r=1); then beta=(s*t*alpha-U)/(r*t), gamma=(s*t*alpha-V)/(r*s) are integers. Conversely each image satisfies the congruences. A basis is (t,s*k),(0,s*r), where s*k=t modulo r. Its determinant has absolute value R. The normalized lattice (U/R,V/R) has coordinate covolume 1/R and metric covolume sqrt(3)/R for Q(u,v)=u^2+v^2+(u-v)^2. This is a real rank-two Euclidean lattice, equivalently equipped with the real Gram matrix of a Hermitian form; it is not a construction of an absolute arithmetic curve.

For the scaled basis after Gauss reduction, let A=Q(x), B=Q(y), E=bilinear(x,y). A<=B and 2|E|<=A. The exact Gram identity A*B-E^2=3*R^2 gives A<=2*R, so the normalized minimum squared norm is at most 2/R. The reduction returns a shortest vector in rank two; the executable also independently enumerates all feasible pairs in the box |U|,|V|<=floor(sqrt(A)), which certifies minimality in every tested case. The Lean candidate covers image congruences, determinant, conditional basis completeness and the reduced-basis inequality, not termination or the full geometric construction.

## Exact CPU replay

Run from repo root: python research/absolute_multiplicity/abs02/replay.py

Local replay on all 9974 coprime unordered positive triples with 2<=c<=256 passed 9974 determinant checks, 29922 image lifts, 9974 Gram and Hermite checks, and 9974 independent shortest-vector enumerations. The row SHA-256 and summary are in expected.json. The corpus is a deterministic exploratory census chosen for this experiment, not a held-out or confirmation split. No fitted parameters.

The arithmetic derivative D(n)=sum_{p|n} n*v_p(n)/p yields an explicit vector with normalized coordinates (D(a)/a-D(b)/b,D(a)/a-D(c)/c). It was nonzero on all 9974 triples, and shortest only at (1,1,2). Its first coordinate vanished at (1,1,2) and (4,27,31). The largest observed ratio of its squared norm to the shortest squared norm was 23818655029706/94766 at (114,137,251). These are finite results; no universal nonvanishing is proved.

## Structural negative result

The normalized lattice, its metric, and its covolume depend only on the ordered radical pattern (r,s,t). The two distinct equations 1+2=3 and 1+8=9 produce identical lattices. There were 18 colliding radical patterns among the 9974 triples. A shortest-vector bound alone cannot recover the exponent data or the size of the specified integer solution. A bound using additional equation-dependent structure is still possible; this is not a disproof of abc or of the existence of an arithmetic geometric argument. The shortest vector is generally unrelated to the arithmetic derivative.

## ABS-03 gate

Study the derivative vector as a marked point rather than the unmarked lattice. With pairwise coprime supports, the equality of all normalized derivative slopes forces each to be an integer; at each prime p this forces p|v_p(n). Prove this local denominator obstruction with a certificate, investigate whether simultaneous equality is possible for coprime additive triples, and compare a p-derivation or jet that records higher prime exponents. Freeze a domain and controls before new measurements. Any proposed global size bound must be proved separately from local congruences and must retain equation-dependent information. No claimed connection to the unpublished Alpöge definition.

## Status

Python exact replay passed locally. Lean is unavailable in the local runtime; the hosted kernel and axiom audits are required before treating the Lean candidate as checked. The existing Mathlib environment is reused without new dependencies.
