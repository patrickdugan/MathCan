# ALPOGE-41: all split-integer second-order recurrences

## Result and domain

For integers u0,u1,p,q, consider u(n+2)=p*u(n+1)+q*u(n). The characteristic polynomial is X^2-pX-q. If D=p^2+4q is a nonnegative square and p+sqrt(D) is even, its roots r=(p+sqrt(D))/2 and s=(p-sqrt(D))/2 are integers; otherwise this implementation returns UnsupportedRoots.

The solver outputs the exact zero set as four fields: membership at 0 and 1, and each parity tail beginning at 2 or 3. A tail is empty, a singleton (absolute index), or all indices of that parity in the tail.

## Mathematical argument

For distinct r,s define A=u1-s*u0 and B=r*u0-u1. Both sides of (r-s)*u(n)=A*r^n+B*s^n satisfy the recurrence and agree at n=0 and 1, with 0^0 interpreted as 1. Induction proves the identity for all n. The factor r-s is nonzero.

On either tail write n=j+2k, j in {2,3}. The right side becomes a*(r^2)^k+b*(s^2)^k, with a=A*r^j and b=B*s^j. A zero root contributes zero throughout each tail. If both coefficients vanish, all indices qualify. If exactly one is nonzero, or both have the same sign, none qualify. Otherwise the previously proved positive-base equation applies to the two absolute coefficients and squared bases. Equal squared bases are handled by the prior solver's equal-base branch. For different magnitudes the reduced-fraction argument gives at most one zero even across both parities, since its absolute exponent is unique.

For a repeated nonzero root r, induction on the recurrence with p=2r,q=-r^2 proves r*u(n)=[r*u0+(u1-r*u0)*n]*r^n. If the slope vanishes, zeros are either all indices or none; otherwise integer division identifies the only possible nonnegative index. For r=s=0 the recurrence is u(n+2)=0, and both tails are all zeros regardless of u0 and u1.

## Replay and proof scope

The independent diagnostic oracle evaluates signed recurrence terms. For p=0, each parity obeys u(n+2)=q*u(n). For q=0 the tail follows u(n+2)=p*u(n+1). For distinct nonzero roots of unequal absolute magnitude, a nontrivial zero implies a reduced positive base >=2 raised to n is bounded by max(|A|,|B|); hence n<=bit_length(max(|A|,|B|))-1. A single active exponential has no zero. For repeated nonzero roots with nonzero slope, any zero satisfies n<=|r*u0|. The oracle uses these proven bounds, not a solution index returned by the solver. It is intentionally diagnostic; the repeated-root bound can be very large.

- 44,217 exhaustive supported recurrences: unordered root pairs in [-8,8] and initial terms in [-8,8].
- 768 public diagnostic cases from 192 roots, grouped in sets of four variants. They include planted, rescaled, shifted and perturbed initial terms.
- 44,985/44,985 complete zero-set agreements; 784,272 direct membership checks, including 576 planted or transported index checks (largest 96).
- 1,089 characteristic-polynomial discovery cases: 135 split and 954 unsupported, checked against an independent enumeration of integer root pairs. Four malformed input cases rejected.
- No confirmation roots generated/accessed. Local Python inventory 3/3 and semantic ledger 8/8 pass; previous mathematical receipts and the new receipt reproduce byte-for-byte.
- The proof is written mathematically; there is no Lean kernel certificate for this extension. The original Alpoge source is still inaccessible and has not been audited. No general Skolem claim or complexity improvement over established order-two algorithms is made.

Reproduce from this directory using python3 skolem_integer_roots.py > /tmp/skolem_integer_roots.json followed by diff -u skolem_integer_roots_receipt.json /tmp/skolem_integer_roots.json. The solver imports the existing positive-root solver unchanged.

## Next gate

Extend the repeated-root formula to u(n)=P(n)*r^n for arbitrary nonzero integer r and integer polynomial P. A nonzero polynomial can be tested at finitely many candidate nonnegative integer roots using a coefficient bound or integer-root divisibility; the zero polynomial is a separate case. Mixed exponential-polynomial terms and nonsplit characteristic polynomials remain outside this result. For DataGoblin, test proof synthesis and abstraction selection on fresh, root-disjoint tasks instead of training for accuracy against an exact solver.
