# ABS-01: arithmetic multiplicity and the Wronskian defect

Base: 8664c6bac3ddbd96582542653f3833b3477f8422. Repository tree checked: no AGENTS.md tracked at base. Uses the existing separate experiments/deligne_mathlib project (Lean and Mathlib v4.35.0). Core MathCan imports are untouched.

Motivation: the December 8, 2026 announcement by Alpöge (https://x.com/__alpoge__/status/2130080183470411888) describes a new definition, Diophantine consequences and an approach via Stepanov. The announcement supplies no proof for the new definition. ABS-01 is independent of these claims and does not identify that definition.

## Function-field anchor

Reuse the existing Mathlib theorem Polynomial.abc (https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/MasonStothers.html). For nonzero pairwise coprime polynomials A+B=C, with derivatives not all zero, the radical R of ABC satisfies max(deg A, deg B, deg C)+1 <= deg R. A classical proof uses W=A'B-AB', nonzero, divisible by ABC/R. By additivity of the derivative and A+B=C, the Wronskians using the other pairs agree up to sign. For each choice of pair, the corresponding upper degree bound on W yields the bound on the omitted polynomial. The abstract cancellation lemma degree_budget records only the final size bookkeeping.

## Integer obstruction and candidate

An additive Leibniz operator D:Z -> Z must vanish. From Leibniz D(1)=2D(1); additivity propagates D(1)=0. For a prime p define D_p(0)=0 and D_p(n)=n v_p(n)/p for n != 0, which is integer-valued and obeys Leibniz since valuations add under products. At 1+(p-1)=p its additive defect is 1. Define W_D(a,b)=D(a)b-aD(b) and Delta_D(a,b)=D(a+b)-D(a)-D(b). Direct expansion gives

    W_D(a,a+b)-W_D(a,b) = -a Delta_D(a,b).

For coprime a,b with p dividing ab, the local Wronskian is divisible by p^(v_p(ab)-1), including the possibility W=0. If p divides c=a+b, both a,b are p-units; W_{D_p}(a,b)=0, which has no useful finite degree or norm bound. The defect obstructs switching pairs as in the polynomial proof. In addition the naive integer inequality c <= rad(abc) fails at 1+8=9, rad(72)=6. This does not contradict abc with epsilon and a constant.

## Local exact replay

Run: python -m pip install sympy==1.14.0; python research/absolute_multiplicity/abs01/replay.py

Local Python/SymPy run passed, including 64 polynomial triples (x^m, (x-1)^n, their sum, 1<=m,n<=8), 21,125 signed integer input pairs across five primes, 21,125 exact defect identities, 4,784 divisibility controls. 11,064 additive defects are nonzero. These are deterministic regression fixtures, not estimates of a population. See expected.json.

Lean candidate: experiments/deligne_mathlib/Deligne04/AbsoluteMultiplicity.lean. Run from experiments/deligne_mathlib: lake update; lake exe cache get; lake env lean Deligne04/AbsoluteMultiplicity.lean. Audit printed axioms. Local Lean unavailable; hosted kernel gate pending. No new axioms or proof placeholders introduced in the candidate.

## Next gate ABS-02

Construct a global auxiliary object with explicitly defined local valuations, a nonvanishing criterion, and an archimedean size or degree bound. Before fitting any parameters, freeze a domain of coprime integer triples, keep the defect D_p above as a negative control, require both exact local certificates and an independent global bound, and reject a certificate if it smuggles the desired abc inequality into a premise. Hermitian lattices and Arakelov degrees are candidates for this enlarged object; the announcement's absolute shtuki have not been supplied. No claim of new absolute geometry, integer abc, or RH is made.
