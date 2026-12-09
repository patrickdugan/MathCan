"""ABS-05: exact equation-sensitive witnesses, Python standard library."""
import hashlib
import json
from math import gcd

LIMIT = 256


def factors(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0)+1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def val(p, n):
    assert n != 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def delta(p, n):
    x = n - n**p
    assert x % p == 0
    return x//p


def main():
    fs = {n: factors(n) for n in range(1,LIMIT+1)}
    stats = dict(triples=0, odd_checks=0, odd_a=0, odd_b=0, odd_c=0,
                 two_checks=0, naive_two_mismatch=0, naive_two_zero=0,
                 polynomial_factor_checks=0, degree_two_mutants_rejected=0)
    first_two_mismatch = None
    max_bits = (0, None)
    max_extra = (0, None)
    h = hashlib.sha256()
    for c in range(2,LIMIT+1):
        for a in range(1,c//2+1):
            b = c-a
            if gcd(a,b) != 1:
                continue
            stats['triples'] += 1
            common = a*b*c
            for label,n in [('a',a),('b',b),('c',c)]:
                for p,e in fs[n].items():
                    if p == 2:
                        # At 2 use the plus-oriented product, including (1,1,2).
                        w = common//2
                        naive = delta(2,a)*b-a*delta(2,b)
                        stats['two_checks'] += 1
                        if naive == 0:
                            stats['naive_two_zero'] += 1
                        elif val(2,naive) != e-1:
                            stats['naive_two_mismatch'] += 1
                            if first_two_mismatch is None:
                                first_two_mismatch = [a,b,c,e,val(2,naive)]
                    else:
                        w = delta(p,a)*b-a*delta(p,b)
                        assert w == a*b*(b**(p-1)-a**(p-1))//p
                        # Even powers factor through b^2-a^2.
                        j = (p-1)//2
                        q = sum((b*b)**(j-1-i)*(a*a)**i for i in range(j))
                        assert p*w == common*(b-a)*q
                        assert w >= common//p
                        stats['odd_checks'] += 1
                        stats['odd_'+label] += 1
                        if w.bit_length() > max_bits[0]:
                            max_bits = (w.bit_length(),[a,b,c,p])
                        extra = w.bit_length()-(common//p).bit_length()
                        if extra > max_extra[0]:
                            max_extra = (extra,[a,b,c,p])
                    assert w != 0 and val(p,w) == e-1
                    assert val(p,common//p) == e-1
                    h.update((json.dumps([a,b,c,p,e,w],separators=(',',':'))+'\n').encode())
    # Fixed polynomial with all three forced factors passes the local tests.
    # Every nonzero quadratic monomial fails at least one specialization.
    polys = [lambda a,b: 1,lambda a,b:a,lambda a,b:b,
             lambda a,b:a*a,lambda a,b:a*b,lambda a,b:b*b]
    controls = []
    for m in range(1,9):
        P = 2**m
        for k in (1,3,5,7,9,11):
            controls.extend([(P,k),(k,P)])
            if k < P:
                controls.append((k,P-k))
    for a,b in controls:
        assert gcd(a,b)==1
        e=val(2,a*b*(a+b))
        assert e>=1
        f=a*b*(a+b)*(1+a-b)
        assert f % (2**(e-1)) == 0
        stats['polynomial_factor_checks'] += 1
    for f in polys:
        assert any(f(a,b) % (2**(val(2,a*b*(a+b))-1)) for a,b in controls)
        stats['degree_two_mutants_rejected'] += 1
    stats.update(limit=LIMIT, first_two_mismatch=first_two_mismatch,
                 max_odd_witness_bits=list(max_bits), max_odd_extra_bits=list(max_extra),
                 row_sha256=h.hexdigest())
    print(json.dumps(stats,sort_keys=True))


if __name__ == '__main__':
    main()
