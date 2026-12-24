# ABS-05: equation-sensitive local witnesses and a polynomial obstruction

Base 596b9e198929681a5cd326080fee197df8421720. Exact-head hosted ABS-01/02/03/04 push run 48076738651 succeeded. Continue PR #364. No AGENTS.md tracked at base.

## Local theorem

Let a,b,c be positive pairwise coprime integers with a+b=c. For odd prime p dividing abc write e=v_p(abc). Set delta_p(n)=(n-n^p)/p, an integer by Fermat's little theorem, and W_p=delta_p(a)b-a delta_p(b)=ab(b^(p-1)-a^(p-1))/p.

If p divides a or b, exactly one is a unit and the difference of their (p-1)-st powers is a unit modulo p. Thus v_p(W_p)=e-1. If p divides c, both a,b are units and b=-a modulo p. Put j=(p-1)/2 and S=sum_{i=0}^{j-1} (b^2)^(j-1-i)(a^2)^i. Then p W_p=abc(b-a)S, and both b-a and S are units at p: S is congruent to j*a^(p-3), with 1<=j<p. Therefore v_p(W_p)=e-1 here as well. The only positive coprime case a=b is (1,1,2), where no odd prime divides abc. The odd-prime formula is nonzero for all eligible triples.

At p=2, exactly one of a,b,c is even. W_2^+=abc/2 is integral and has the same exact valuation e-1. This is an explicitly chosen different witness, not the original Fermat-quotient Wronskian. The latter is ab(b-a)/2 and can have the wrong valuation when c is even: 1+3=4 gives W_2=3 (valuation 0 rather than 1). It vanishes at 1+1=2. For each odd prime, abc/p itself is an elementary baseline with the same valuation and generally far smaller size. Nothing here yields independent control of integer heights.

## Fixed-polynomial no-go theorem

Let F in Z[A,B]. Suppose for even ONE fixed prime p and every positive coprime integer pair (a,b), if p divides ab(a+b) then p^(v_p(ab(a+b))-1) divides F(a,b). Divisibility includes F(a,b)=0. Then A*B*(A+B) divides F in Z[A,B].

Proof: Fix any positive integer b coprime to p and choose a=p^m. Since a,b are coprime and a+b is a p-unit, p^(m-1)|F(p^m,b). Integer polynomial evaluation gives F(p^m,b)=F(0,b) mod p^m. Hence p^(m-1)|F(0,b) for arbitrarily large m, so F(0,b)=0. Infinitely many such b imply F(0,B) is identically zero. This proves A|F. Symmetry gives B|F. Finally fix a positive p-unit a and take b=p^m-a>0 for arbitrarily large m. The pair is coprime and p divides c=p^m with exponent m. Thus p^(m-1)|F(a,p^m-a) and F(a,p^m-a)=F(a,-a) mod p^m. Consequently F(a,-a)=0 for infinitely many a, so (A+B)|F. These three nonassociate irreducible linear factors are pairwise relatively prime in Q[A,B]. Their product divides F there, and Gauss's lemma (or repeated monic division) gives divisibility in Z[A,B].

Consequences: a nonzero fixed polynomial witness has degree d>=3. Moreover on some positive coprime ray (a,b)=(n,qn+1), q a fixed positive integer chosen with leading homogeneous form F_d(1,q) nonzero, |F(a,b)| is asymptotic to |F_d(1,q)|n^d. Thus no such polynomial has a uniform subcubic bound on the entire positive coprime domain. This excludes fixed integer polynomial witnesses of total degree at most two; it does not exclude rational, adaptive, non-polynomial, vector-valued, or genuinely arithmetic-geometric constructions.

## The independent global inequality

Put R=rad(abc). Any common nonzero integer witness w carrying the required multiplicities at all primes satisfies abc/R | w, so |w|>=abc/R. For 0<delta<1, an independent bound |w|<=K*ab*c^delta would imply c^(1-delta)<=K*R, i.e. abc with epsilon=delta/(1-delta). Conversely that abc bound would allow the trivial witness w=abc/R to meet the size target with a suitably related constant. Thus the existence of such an integer witness with this upper bound is equivalent to the corresponding abc estimate; local divisibility does not establish it. Any method that posits this upper bound as a premise has shifted the original problem into that premise.

## Replay and status

Preselected exploratory domain: all 9974 positive coprime unordered triples with c<=256; all primes dividing abc, with the p=2 control and a fixed polynomial specialization family (m=1..8 and odd k=1,3,5,7,9,11). No fitted parameters or confirmation cohort. Local Python 3.13.5 exact replay passed: 39413 odd prime valuation and factorization checks, 9974 corrected p=2 checks, 3358 wrong naive p=2 valuations, one naive zero, 133 polynomial factor controls, and all six degree<=2 monomial mutants rejected. Max odd witness 1996 bits at (5,251,256,p=251); largest bit-length excess over abc/p was 1985 at (1,251,252,p=251). The receipt includes deterministic row SHA-256. Run from root: python research/absolute_multiplicity/abs05/replay.py. Local py_compile passed. Lean is unavailable locally; fresh hosted kernel audit pending. The Lean candidate audits the Wronskian algebra, division, unbounded divisibility, quadratic obstruction and common-witness lower bound. It does not formalize the entire arbitrary-polynomial or prime valuation theorem yet.

## ABS-06 gate

Consider rational auxiliary sections instead of fixed integer polynomials. For a reduced rational function F/G with integral coprime polynomial numerator and denominator and no denominator zeros in the admissible domain, test whether its valuation constraint forces the numerator to contain A*B*(A+B) and the denominator to avoid those same divisors. Use signed valuation (pole) accounting at finite and infinite places; derive any height bound from independently verified properties, not abc itself. Start with the exact identity for cancellation of factors and the three specialization families above, including excluded-denominator and zero controls. The conjectural absolute geometry remains outside the claims.
