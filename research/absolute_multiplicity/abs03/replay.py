"""ABS-03: exact exponent-residue and reciprocal-mark audits (stdlib only)."""
import hashlib
import json
from fractions import Fraction
from math import gcd, prod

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
    return tuple(out)


def radical(fs):
    return prod(p for p, _ in fs)


def numerator(fs, r, k):
    return sum(e*(r//p)**k for p, e in fs)


def decode(U, V, R, supports, k):
    # Each support is a tuple of primes only; exponent data are not inputs.
    out = []
    for support, w in zip(supports, (U, -U, -V)):
        exps = []
        for p in support:
            m = p**k
            exps.append((p, w*pow((R//p)**k, -1, m) % m))
        out.append(tuple(exps))
    return tuple(out)


def main():
    fs = {n: factors(n) for n in range(1, LIMIT+1)}
    rs = {n: radical(f) for n, f in fs.items()}
    ns = {k: {n: numerator(fs[n], rs[n], k) for n in fs} for k in DEPTHS}
    reciprocals = {n: sum((Fraction(1,p**e) for p,e in f), Fraction(0))
                   for n,f in fs.items()}
    assert all(v.denominator == n for n,v in reciprocals.items())
    stats = {str(k): dict(residue_checks=0, exact_recovery=0, zero_mark=0,
                          first_coordinate_zero=0, max_scaled_denominator_bits=0)
             for k in DEPTHS}
    first_depth = {str(k): 0 for k in DEPTHS}
    counts = dict(triples=0, reciprocal_denominator_checks=0,
                  reciprocal_recovery_checks=0, reciprocal_zero_mark=0,
                  max_reciprocal_denominator_bits=0)
    digest = hashlib.sha256()
    for c in range(2,LIMIT+1):
        for a in range(1,c//2+1):
            b = c-a
            if gcd(a,b) != 1:
                continue
            f = (fs[a],fs[b],fs[c])
            r,s,t = rs[a],rs[b],rs[c]
            R = r*s*t
            supports = tuple(tuple(p for p,_ in g) for g in f)
            row = [a,b,c]
            found = False
            for k in DEPTHS:
                i,j,l = (ns[k][n] for n in (a,b,c))
                U = (s*t)**k*i-(r*t)**k*j
                V = (s*t)**k*i-(r*s)**k*l
                recovered = decode(U,V,R,supports,k)
                expected = tuple(tuple((p,e%(p**k)) for p,e in g) for g in f)
                assert recovered == expected
                st = stats[str(k)]
                st['residue_checks'] += sum(map(len,f))
                exact = recovered == f
                st['exact_recovery'] += exact
                if exact and not found:
                    first_depth[str(k)] += 1
                    found = True
                st['zero_mark'] += U == V == 0
                st['first_coordinate_zero'] += U == 0
                if exact:
                    assert U or V
                    assert tuple(prod(p**e for p,e in g) for g in recovered) == (a,b,c)
                st['max_scaled_denominator_bits'] = max(st['max_scaled_denominator_bits'], (R**k).bit_length())
                row.extend((U,V))
            assert found and recovered == f and (U or V)
            x,y = reciprocals[a]-reciprocals[b], reciprocals[a]-reciprocals[c]
            A,B,C = x.denominator,y.denominator,(y-x).denominator
            assert (A,B,C) == (a*b,a*c,b*c)
            assert (gcd(A,B),gcd(A,C),gcd(B,C)) == (a,b,c)
            assert x or y
            counts['reciprocal_denominator_checks'] += 3
            counts['reciprocal_recovery_checks'] += 1
            counts['reciprocal_zero_mark'] += x == y == 0
            counts['max_reciprocal_denominator_bits'] = max(counts['max_reciprocal_denominator_bits'],A.bit_length(),B.bit_length(),C.bit_length())
            row.extend((x.numerator,x.denominator,y.numerator,y.denominator))
            digest.update((json.dumps(row,separators=(',',':'))+'\n').encode())
            counts['triples'] += 1
    # Exact fixed-depth alias controls outside the additive-triple domain.
    # Prime-power supports 2, 3, 5 with exponent p^k give J_k=1 each.
    controls = []
    for k in DEPTHS:
        f = tuple(((p,p**k),) for p in (2,3,5))
        assert all(Fraction(numerator(g,radical(g),k),radical(g)**k)==1 for g in f)
        # The third integer is odd, and the first two have sum odd; show inequality by size.
        assert 2**(2**k)+3**(3**k)<5**(5**k)
        controls.append(k)
    assert reciprocals[4] != 2*reciprocals[2]
    result = dict(limit=LIMIT, depths=stats, minimum_recovery_depth=first_depth,
                  fixed_depth_nonadditive_zero_controls=controls,
                  reciprocal_nonadditivity_control=True,
                  row_sha256=digest.hexdigest(), **counts)
    print(json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    main()
