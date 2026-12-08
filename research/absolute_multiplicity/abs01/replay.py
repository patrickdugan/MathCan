"""ABS-01 exact controls. Run with Python 3 and sympy==1.14.0."""
import json
from math import gcd
from sympy import Poly, QQ, symbols

x = symbols('x')

def v(p, n):
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def d(p, n):
    return n * v(p, n) // p if n and n % p == 0 else 0

def w(p, a, b):
    return d(p, a)*b - a*d(p, b)

def main():
    poly = 0
    for m in range(1, 9):
        for n in range(1, 9):
            a, b = Poly(x**m, x, domain=QQ), Poly((x-1)**n, x, domain=QQ)
            c = a+b
            r = (a*b*c).sqf_part()
            e = (a*b*c).exquo(r)
            W = a.diff()*b-a*b.diff()
            assert a.gcd(b).degree() == 0 and not W.is_zero
            assert W.rem(e).is_zero
            assert W == a.diff()*c-a*c.diff()
            assert max(a.degree(), b.degree(), c.degree())+1 <= r.degree()
            poly += 1
    leibniz = defect_identity = local_bound = add_fail = 0
    for p in (2, 3, 5, 7, 11):
        assert d(p, 1)+d(p, p-1) == 0 and d(p, p) == 1
        for a in range(-32, 33):
            for b in range(-32, 33):
                assert d(p, a*b) == a*d(p,b)+b*d(p,a)
                leibniz += 1
                delta = d(p,a+b)-d(p,a)-d(p,b)
                assert w(p,a,a+b)-w(p,a,b) == -a*delta
                defect_identity += 1
                add_fail += delta != 0
                if a*b and gcd(a,b) == 1 and (a*b) % p == 0:
                    assert w(p,a,b) % (p**(v(p,a*b)-1)) == 0
                    local_bound += 1
    # The naive integer analogue c <= rad(abc) is already false.
    assert 1+8 == 9 and gcd(8,9) == 1 and 9 > 2*3
    result = dict(polynomial_triples=poly, leibniz_checks=leibniz,
                  wronskian_defect_checks=defect_identity,
                  local_multiplicity_checks=local_bound,
                  nonzero_additive_defects=add_fail,
                  naive_integer_counterexample=[1,8,9,6])
    print(json.dumps(result, sort_keys=True))

if __name__ == '__main__':
    main()
