"""Exact two-positive-integer-root Skolem fragment, with independently replayed certificates.

u_n = a*r**n - b*s**n, a,b,r,s positive integers, n >= 0.
No claim about general linear recurrences. Uses standard library only.
"""
from collections import Counter
from dataclasses import asdict, dataclass, replace
import itertools
import json
from math import gcd
import random


@dataclass(frozen=True)
class Certificate:
    kind: str
    n: int = 0
    q: int = 1


def check_domain(a, b, r, s):
    if any(type(x) is not int or x <= 0 for x in (a, b, r, s)):
        raise ValueError('require four positive integers')


def solve(a, b, r, s):
    check_domain(a, b, r, s)
    if r == s:
        return Certificate('all' if a == b else 'same_base_no'), 0
    if r < s:
        a, b, r, s = b, a, s, r
    d, g = gcd(r, s), gcd(a, b)
    R, S, A, B = r//d, s//d, a//g, b//g
    n, q, divisions = 0, B, 0
    while q > 1:
        quotient, remainder = divmod(q, R)
        divisions += 1
        if remainder:
            return Certificate('denominator_no', n, q), divisions
        q = quotient
        n += 1
    return Certificate('unique' if A == S**n else 'numerator_no', n), divisions


def verify(a, b, r, s, cert):
    """Reject malformed witnesses before exponentiation; no calls to solve()."""
    check_domain(a, b, r, s)
    if type(cert) is not Certificate or type(cert.n) is not int or type(cert.q) is not int:
        return False
    if not isinstance(cert.kind, str) or cert.n < 0 or cert.q < 1:
        return False
    if r == s:
        return cert == Certificate('all' if a == b else 'same_base_no')
    if r < s:
        a, b, r, s = b, a, s, r
    d, g = gcd(r, s), gcd(a, b)
    R, S, A, B = r//d, s//d, a//g, b//g
    if cert.n >= B.bit_length() or cert.q > B:
        return False
    # A certified decomposition B = R^n q. A non-unit residual not divisible
    # by R rules out B being any pure R power (R >= 2).
    if B != R**cert.n * cert.q:
        return False
    if cert.kind == 'denominator_no':
        return cert.q > 1 and cert.q % R != 0
    if cert.q != 1:
        return False
    if cert.kind == 'numerator_no':
        return A != S**cert.n
    if cert.kind == 'unique':
        # Check both the normalized identity and the original integer sequence.
        return A == S**cert.n and a*r**cert.n == b*s**cert.n
    return False


def outcome(cert):
    if cert.kind == 'all':
        return 'all', None
    if cert.kind == 'unique':
        return 'unique', cert.n
    return 'none', None


def recurrence_oracle(a, b, r, s):
    """Independent signed recurrence evaluation on the certified finite bound.

    Distinct bases imply n <= bit_length(max(a,b))-1 for any zero; this
    follows from the same mathematical bound, not from the solver's exponent.
    Evaluate every n in the bound, including both endpoints.
    """
    if r == s:
        return ('all' if a == b else 'none', None), 1
    bound = max(a, b).bit_length()-1
    cur, nxt = a-b, a*r-b*s
    zeros = []
    for n in range(bound+1):
        if cur == 0:
            zeros.append(n)
        cur, nxt = nxt, (r+s)*nxt - r*s*cur
    assert len(zeros) <= 1
    return (('unique', zeros[0]) if zeros else ('none', None)), bound+1


def crossing_oracle(a, b, r, s):
    """Independent exact monotone ratio crossing via doubling and bisection.

    Does not use gcd, the finite-bound lemma or certificate generation.
    """
    if r == s:
        return ('all' if a == b else 'none', None), 1
    if r < s:
        a, b, r, s = b, a, s, r
    probes = 0
    def sign(n):
        nonlocal probes
        probes += 1
        x = a*r**n - b*s**n
        return (x > 0) - (x < 0)
    c0 = sign(0)
    if c0 >= 0:
        return (('unique', 0) if c0 == 0 else ('none', None)), probes
    lo, hi = 0, 1
    while sign(hi) < 0:
        lo, hi = hi, hi*2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sign(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (('unique', hi) if sign(hi) == 0 else ('none', None)), probes


def open_roots():
    """512 public diagnostic roots. No held/confirmation roots generated."""
    rng = random.Random(4108)
    for i in range(128):
        R, S = rng.randrange(3, 17), rng.randrange(2, 16)
        while R <= S or gcd(R, S) != 1:
            R, S = rng.randrange(3, 17), rng.randrange(2, 16)
        n = rng.randrange(1, 97)
        g, d = rng.randrange(1, 100), rng.randrange(1, 100)
        a, b, r, s = g*S**n, g*R**n, d*R, d*S
        variants = [('planted', (a,b,r,s), ('unique',n)),
                    ('numerator_mismatch', (a*S,b,r,s), ('none',None)),
                    ('denominator_mismatch', (a,b*R+g,r,s), ('none',None)),
                    ('reversed', (b,a,s,r), ('unique',n))]
        # All four cases share a root; do not split variants across folds.
        for label, args, expected in variants:
            yield f'open-{i:03d}', label, args, expected


def replay():
    groups = {}
    for label, cases in [('exhaustive', ((None, 'grid', t, None) for t in itertools.product(range(1,17), repeat=4))),
                         ('open_diagnostic', open_roots())]:
        counts, classes, certs, ops, mutation = Counter(), Counter(), Counter(), Counter(), Counter()
        max_n = 0
        for root, family, args, expected in cases:
            cert, divisions = solve(*args)
            assert verify(*args, cert), (args, cert)
            rec, steps = recurrence_oracle(*args)
            cross, probes = crossing_oracle(*args)
            out = outcome(cert)
            assert out == rec == cross, (args, out, rec, cross)
            if expected is not None:
                assert out == expected, (args, out, expected)
            counts[family] += 1
            classes[out[0]] += 1
            certs[cert.kind] += 1
            ops.update({'solver_divmods': divisions, 'recurrence_terms': steps, 'crossing_probes': probes})
            if out[1] is not None:
                max_n = max(max_n, out[1])
            for name, bad in [('bad_exponent', replace(cert, n=cert.n+1)),
                              ('bad_quotient', replace(cert, q=cert.q+1)),
                              ('unknown_kind', replace(cert, kind='forged'))]:
                assert not verify(*args, bad), (args, cert, bad)
                mutation[name] += 1
        groups[label] = {'cases': sum(counts.values()), 'case_families': dict(counts),
                         'outcomes': dict(classes), 'certificate_kinds': dict(certs),
                         'operation_counts': dict(ops), 'rejected_mutations': dict(mutation),
                         'max_unique_zero_index': max_n}
    for args in [(0,1,2,1), (1,1,0,1), (-1,1,2,1), (True,1,2,1)]:
        try:
            solve(*args)
        except ValueError:
            pass
        else:
            raise AssertionError(args)
    return {'schema': 'alpoge41-skolem-two-root-v1', 'domain': 'positive integer a,b,r,s; n >= 0',
            'groups': groups, 'open_diagnostic_roots': 128, 'confirmation_access': 0,
            'invalid_domain_cases_rejected': 4,
            'scope': 'exact restricted arithmetic fragment; no general Skolem algorithm or Lean verification'}


if __name__ == '__main__':
    print(json.dumps(replay(), sort_keys=True, indent=2))
