"""Optional independent SymPy cross-check of minimal rational recurrence."""
from fractions import Fraction
from sympy import Poly, symbols, QQ
from transfer import generating_certificate, make_tasks, term, CAP, bm_steps

if __name__ == "__main__":
    z=symbols("z")
    total=0
    for split, family, ident, rows in make_tasks():
        p,q=generating_certificate(rows)
        P=Poly.from_list(list(reversed(p)),gens=z,domain=QQ)
        Q=Poly.from_list(list(reversed(q)),gens=z,domain=QQ)
        R=Q.exquo(P.gcd(Q))
        R=Poly(R/R.eval(0),z,domain=QQ)
        L,c=list(bm_steps([term(rows,n) for n in range(CAP)]))[-1]
        assert L==R.degree() and tuple(Fraction(v) for v in reversed(R.all_coeffs()))==c, ident
        total+=1
    print("Independent SymPy reduced-denominator comparison:",total,"/",total)
