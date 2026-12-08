"""ABS-04: exact projective heights of marked coprime triples."""
import hashlib
import json
from fractions import Fraction
from math import gcd, lcm, prod

LIMIT = 1024
DEPTHS = (1, 2, 3, 4)


def factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def point(A, B, C):
    x, y, z = A-B, A-C, B-C
    d = lcm(x.denominator, y.denominator, z.denominator)
    coords = [d, *(int(d*v) for v in (x,y,z))]
    assert gcd(*coords) == 1
    H = max(map(abs, coords))
    assert Fraction(H,d) == max(1,abs(x),abs(y),abs(z))
    return d,H


def main():
    fs = {n:factors(n) for n in range(1,LIMIT+1)}
    rs = {n:prod(p for p,e in f) for n,f in fs.items()}
    J = {k:{n:sum((Fraction(e,p**k) for p,e in f),Fraction(0))
            for n,f in fs.items()} for k in DEPTHS}
    D = {k:{n:prod(p**max(k-vp(e,p),0) for p,e in f)
            for n,f in fs.items()} for k in DEPTHS}
    F = {n:sum((Fraction(1,p**e) for p,e in f),Fraction(0)) for n,f in fs.items()}
    for k in DEPTHS:
        assert all(J[k][n].denominator == D[k][n] for n in fs)
    assert all(F[n].denominator == n for n in fs)
    depths = {str(k):dict(height_checks=0,finite_loss=0,arch_trivial=0,
                          height_below_c=0,recoverable_below_c=0,
                          first_below_c=None,first_recoverable_below_c=None)
              for k in DEPTHS}
    totals = dict(triples=0, adaptive_checks=0, reciprocal_checks=0,
                  reciprocal_arch_trivial=0)
    digest = hashlib.sha256()
    for c in range(2,LIMIT+1):
        for a in range(1,c//2+1):
            b = c-a
            if gcd(a,b) != 1:
                continue
            R = rs[a]*rs[b]*rs[c]
            row = [a,b,c]
            adaptive = (c.bit_length()-1).bit_length()
            for k in DEPTHS:
                d,H = point(*(J[k][n] for n in (a,b,c)))
                assert d == D[k][a]*D[k][b]*D[k][c]
                assert R**k % d == 0
                # Exact integer form of the arch bound using floor(log2 c).
                assert H*2**k <= d*max(2**k,c.bit_length()-1)
                st = depths[str(k)]
                st['height_checks'] += 1
                st['finite_loss'] += d < R**k
                st['arch_trivial'] += H == d
                st['height_below_c'] += H < c
                rec = all(e < p**k for n in (a,b,c) for p,e in fs[n])
                st['recoverable_below_c'] += rec and H < c
                if H < c and st['first_below_c'] is None:
                    st['first_below_c'] = [a,b,c,d,H]
                if rec and H < c and st['first_recoverable_below_c'] is None:
                    st['first_recoverable_below_c'] = [a,b,c,d,H]
                if k == adaptive:
                    assert rec and H == d
                    totals['adaptive_checks'] += 1
                row.extend((d,H))
            d,H = point(*(F[n] for n in (a,b,c)))
            assert d == a*b*c and H >= a*b*c
            totals['reciprocal_checks'] += 1
            totals['reciprocal_arch_trivial'] += H == d
            row.extend((d,H))
            digest.update((json.dumps(row,separators=(',',':'))+'\n').encode())
            totals['triples'] += 1
    # Unbounded non-additive family (1,2^(2^j-1),3).
    # At depth j all exponents recover, arch height is trivial, H=6^j.
    controls = []
    for j in range(2,13):
        m = 2**j-1
        assert m > 1
        d,H = point(Fraction(0), Fraction(m,2**j), Fraction(1,3**j))
        assert d == H == 6**j and m < 2**j
        controls.append([j,m,H])
    assert totals['adaptive_checks'] == totals['triples']
    print(json.dumps(dict(limit=LIMIT,depths=depths,nonadditive_family=controls,
                          row_sha256=digest.hexdigest(),**totals),sort_keys=True))


if __name__ == '__main__':
    main()
