# LWE-ALG-01: proof obligations and structural obstruction

## Independent-form corollary

For a fixed alphabet E of cardinality r<q, the correct encoding under b=As+e is f_i(x)=prod_{u in E}(L_i(x)-b_i+u). Its leading form is L_i^r. The generalized shadow bound in README gives gamma(h)=(h/(r+1))^(1-r/D).

For an independent uniform form the multiplicity argument of Kothari et al., Lemma 4.15, applied to a nonzero rho-minor of degree at most r*rho gives E[X|W]>=eta*rho, eta=1-r/q. Since 0<=X<=rho and gamma<=rho, Y=min(X/gamma,1) >= X/rho, so its conditional mean is at least eta. Use Y=1 once the residual dimension vanishes. On failure to span, sum Y <= integral_0^H du/gamma(u) = (r+1)^(1-r/D)*(D/r)*H^(r/D). For r<D<=n, H<= (2en/D)^D; the integral is at most (r+1)*(2e)^r*n^r/(r*D^(r-1)). With m at least twice this bound divided by eta, Azuma gives failure probability at most exp(-eta^2*m/8). This is a homogeneous spanning theorem with independent rows.

The remaining quotient-decoder step requires checking the generalized degree-r reduction and algorithmic saturation lemmas in §4.2; a unique solution alone does not substitute for that check. The screenshot's union bound follows from fixed s,e and independent rows: each other candidate survives with probability (r/q)^m. The screenshot's cubic constant 512 is sufficient since 2*4*(2e)^3/3<512.

## Structured orbit: an abstract character decomposition

Let L_j=sum_c zeta_c^j ell_c with zeta_c^d=-1. In the degree-r expansion, group terms by the product of the r component eigenvalues, indexed by the finite set of distinct characters. Then L_j^r=sum_ch chi^j P_ch. All chi satisfy chi^d=(-1)^r; the resulting Vandermonde evaluation matrix has independent columns. This change of coordinates on the stack of contractions preserves its joint kernel. Thus the joint kernel equals the intersection of the kernels for the character-grouped homogeneous polynomials P_ch. Character counts alone do not control rank, since kernels can overlap or coincide on W.

The full-support pure-component obstruction in README shows that support cardinality cannot guarantee a multiplicative gain. A possible mathematical invariant must track the joint images or kernel intersections after restricting to W, not just the number of occupied components. No general nontrivial uncertainty bound on these intersections is established here.

## Qualification ledger

- A: general shadow proof written; independent review pending.
- B: 225 exact finite-family inequalities checked.
- C: pure-component obstruction proved and 2304 small cases checked.
- D: full-support counterexample verified for four support sizes.
- E: independent-direction abstract controls verified, no decoding benchmark.
- F: character decomposition and counterexample delimit the conjecture; general mixed-component inequality remains open.
- G: pointwise kernel lemma staged; Lean 4.35 compilation and formal Borel/shadow theory remain open.

No production parameter or key-recovery experiment is part of this campaign.
