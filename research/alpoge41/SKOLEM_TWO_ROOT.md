# ALPOGE-41: exact two-root Skolem fragment

Status: arithmetic theorem with elementary proof and CPU replay; no Lean certification or original frontier statement audit.

## Domain and theorem

Let a,b,r,s be positive integers, and let u(n)=a*r^n-b*s^n for n>=0. This is an order-at-most-two linear recurrence with u(0)=a-b, u(1)=ar-bs and u(n+2)=(r+s)u(n+1)-rs*u(n).

If r=s, all indices are zeros when a=b; otherwise there are none. If r<s, exchange (a,r) and (b,s), which negates u and preserves its zeros. Hence assume r>s. Write d=gcd(r,s), g=gcd(a,b), R=r/d, S=s/d, A=a/g, B=b/g. Then R>S>=1, gcd(R,S)=gcd(A,B)=1.

A zero is equivalent to A*R^n=B*S^n, or A/B=S^n/R^n. Powers of coprime positive integers are coprime, so uniqueness of reduced positive rational fractions gives A=S^n and B=R^n, and these identities suffice for a zero. Since R>=2, n is unique if it exists and 2^n<=B<=max(a,b). Thus n<=bit_length(max(a,b))-1. This bound follows before any search, including n=0.

Divide B repeatedly by R. If the final residual q is greater than one and not divisible by R, B=R^n*q certifies that B is not a pure R power. Otherwise q=1 and B=R^n; compare A to S^n. This proves soundness and completeness for the stated domain, including the equal-base branch.

## Reproduction

Run from this directory: python3 skolem_two_root.py > /tmp/skolem.json; diff -u skolem_two_root_receipt.json /tmp/skolem.json.

- 65,536 exhaustive inputs (a,b,r,s in 1..16), plus 512 public diagnostic cases grouped into 128 roots with four related variants per root.
- All 66,048 certificates accepted; all outcomes agree with both a bounded signed recurrence oracle and a monotone-ratio doubling/bisection oracle. The latter uses neither gcd nor the finite-bound lemma.
- Three certificate mutations per case: 198,144 rejected. Four malformed domain cases rejected.
- Public diagnostics: 256 unique-zero and 256 no-zero cases; largest zero index 95. Exhaustive grid: 256 all-zero, 4,564 unique-zero, 60,716 no-zero cases.
- The receipt records heterogeneous operation counts, which cannot be compared as equal-cost operations. No runtime or asymptotic superiority claim is made.
- All roots public diagnostics only, with no held confirmation generated or accessed. Keep all four variants together if creating a future split. These are synthetic exercises independently authored from the elementary theorem, not the original ALPOGE-41 holdout statements.

The Python certificate verifier checks reduced-fraction identities and obstructions without calling the solver. It shares exact integer arithmetic and gcd with the solver. The finite-bound recurrence oracle uses a theorem established above; the crossing oracle follows from strict monotonicity of (r/s)^n for r>s. Bounded empirical replay supplements the mathematical argument; it does not replace Lean kernel verification.

## Next mathematical gate

Formalize coprime-power preservation and reduced-fraction uniqueness, then prove the zero equivalence and the finite-bound corollary in an appropriate pinned Lean/Mathlib environment. Do not claim a general Skolem decision procedure: arbitrary integer recurrences can have more roots, negative or complex roots, repeated roots, or polynomial factors. The existing exact symbolic solver already reaches the ceiling on this fragment; there is no justified GPU training gate for answer accuracy on these tasks. A reasoning gym should measure transfer of proof construction and hypothesis identification, on independently authored fresh tasks, against this exact oracle. No original statement acquisition, semantic verification, or training has been performed in this phase.
