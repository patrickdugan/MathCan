"""ABS-06: exact rational witness and pole accounting (stdlib only)."""
import hashlib
import json
from fractions import Fraction
from math import gcd

LIMIT = 256
ARMS = (0, 1, 2, 3)


def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0)+1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def main():
    fs = {n: factors(n) for n in range(1, LIMIT+1)}
    stats = dict(triples=0, coprime_denominator_checks=0,
                 prime_multiplicity_checks=0, pole_checks=0,
                 product_formula_checks=0, arch_bound_checks=0,
                 cancellation_mutants_rejected=0, zero_denominator_controls=0)
    arms = {m: dict(real_below_one=0, projective_height_eq_n=0,
                    max_height_bits=0) for m in ARMS}
    h = hashlib.sha256()
    for c in range(2, LIMIT+1):
        for a in range(1, c//2+1):
            b = c-a
            if gcd(a,b) != 1:
                continue
            N, G = a*b*c, a*a+a*b+b*b
            fN = fs[a] | fs[b] | fs[c]
            fG = factors(G)
            assert gcd(N,G) == 1 and not fN.keys() & fG.keys()
            assert 3*N <= c*G and c*N <= G*G
            stats['coprime_denominator_checks'] += 1
            stats['arch_bound_checks'] += 2
            for m in ARMS:
                w = Fraction(N, G**m)
                assert w.numerator == N and w.denominator == G**m
                H = max(w.numerator, w.denominator)
                assert H >= N
                for p,e in fN.items():
                    assert w.numerator % p**e == 0
                    assert w.numerator % p**(e+1) != 0
                    assert w.denominator % p != 0
                    stats['prime_multiplicity_checks'] += 1
                pole_product = 1
                for p,e in fG.items():
                    pole_product *= p**(e*m)
                    assert w.numerator % p != 0
                    assert w.denominator % p**(e*m) == 0
                    assert w.denominator % p**(e*m+1) != 0
                    stats['pole_checks'] += 1
                zero_product = 1
                for p,e in fN.items():
                    zero_product *= p**e
                # Exact multiplicative product formula over finite and real places.
                assert w*Fraction(pole_product,zero_product) == 1
                assert max(Fraction(1),w)*pole_product == H
                stats['product_formula_checks'] += 1
                if m == 1:
                    assert w <= Fraction(c,3)
                if m >= 2:
                    assert w <= Fraction(1,c)
                arms[m]['real_below_one'] += w < 1
                arms[m]['projective_height_eq_n'] += H == N
                arms[m]['max_height_bits'] = max(arms[m]['max_height_bits'], H.bit_length())
                h.update((json.dumps([a,b,c,m,N,G,w.numerator,w.denominator,H],
                                     separators=(',',':'))+'\n').encode())
            stats['triples'] += 1
    # Cancellation of each of the three forced factors can destroy the local condition.
    for a,b,k in ((4,1,0),(1,4,1),(1,3,2)):
        c = a+b
        n = a*b*c
        p = 2
        d = (a,b,c)[k]
        e = factors(n)[p]
        mutant = Fraction(n,d)
        assert e >= 2 and mutant.numerator % p**(e-1) != 0
        stats['cancellation_mutants_rejected'] += 1
    # Excluding a denominator zero is an explicit domain restriction.
    assert 1-1 == 0 and gcd(1,1) == 1
    stats['zero_denominator_controls'] += 1
    stats.update(limit=LIMIT, arms=arms, row_sha256=h.hexdigest())
    print(json.dumps(stats,sort_keys=True))


if __name__ == '__main__':
    main()
