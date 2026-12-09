"""Decide zeros of u[n+2]=p*u[n+1]+q*u[n] for split integer roots.

ZeroSet encodes n=0, n=1 and the two parity tails (n>=2).
Unsupported characteristic polynomials raise UnsupportedRoots.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
import json
from math import isqrt
import random

from skolem_two_root import solve as positive_solve, outcome as positive_outcome

ALL = 'all'


class UnsupportedRoots(ValueError):
    pass


@dataclass(frozen=True)
class ZeroSet:
    at0: bool
    at1: bool
    even_tail: int | str | None
    odd_tail: int | str | None

    def contains(self, n):
        if type(n) is not int or n < 0:
            raise ValueError('index must be a nonnegative integer')
        if n == 0:
            return self.at0
        if n == 1:
            return self.at1
        lane = self.odd_tail if n % 2 else self.even_tail
        return lane == ALL or lane == n

    def valid(self):
        if type(self.at0) is not bool or type(self.at1) is not bool:
            return False
        for j, lane in ((2, self.even_tail), (3, self.odd_tail)):
            if lane is None or lane == ALL:
                continue
            if type(lane) is not int or lane < j or lane % 2 != j % 2:
                return False
        return True


def roots(p, q):
    if type(p) is not int or type(q) is not int:
        raise ValueError('integer recurrence coefficients required')
    d = p*p+4*q
    if d < 0:
        raise UnsupportedRoots('negative discriminant')
    t = isqrt(d)
    if t*t != d or (p+t) % 2:
        raise UnsupportedRoots('characteristic polynomial does not split over integers')
    return (p+t)//2, (p-t)//2


def parity_tail(A, B, r, s, j):
    # n=j+2k, j=2 or 3. Zero bases vanish before either tail starts.
    a, b = A*r**j, B*s**j
    if a == b == 0:
        return ALL
    if a == 0 or b == 0 or (a > 0) == (b > 0):
        return None
    # Both active bases are nonzero and both squared bases are positive.
    cert, _ = positive_solve(abs(a), abs(b), r*r, s*s)
    kind, k = positive_outcome(cert)
    if kind == 'all':
        return ALL
    if kind == 'none':
        return None
    return j+2*k


def solve(u0, u1, p, q):
    if type(u0) is not int or type(u1) is not int:
        raise ValueError('integer initial terms required')
    r, s = roots(p, q)
    head = (u0 == 0, u1 == 0)
    if r != s:
        A, B = u1-s*u0, r*u0-u1
        return ZeroSet(*head, *(parity_tail(A, B, r, s, j) for j in (2, 3)))
    if r == 0:
        return ZeroSet(*head, ALL, ALL)
    a, b = r*u0, u1-r*u0
    if b == 0:
        lane = ALL if a == 0 else None
        return ZeroSet(*head, lane, lane)
    n, rem = divmod(-a, b)
    if rem or n < 2:
        return ZeroSet(*head, None, None)
    return ZeroSet(*head, n if n % 2 == 0 else None, n if n % 2 else None)


def recurrence_oracle(u0, u1, p, q, r, s):
    """Independent finite signed recurrence evaluation on proven bounds.

    The supplied roots are used only for choosing the bound and periodic case;
    the terms themselves use the recurrence and never the closed form or
    positive solver. The repeated-root bound can be exponentially large in
    input bit length; this is a diagnostic oracle, not a production algorithm.
    """
    assert r+s == p and -r*s == q
    head = (u0 == 0, u1 == 0)
    u2, u3 = p*u1+q*u0, p*(p*u1+q*u0)+q*u1
    if q == 0 or p == 0 or u0 == u1 == 0:
        # For q=0 the tail is zero or nonzero throughout (after n=1),
        # and for p=0 each parity tail is zero or nonzero throughout.
        return ZeroSet(*head, ALL if u2 == 0 else None, ALL if u3 == 0 else None)
    if r == s:
        if u1 == r*u0:
            lane = ALL if u0 == 0 else None
            return ZeroSet(*head, lane, lane)
        bound = abs(r*u0)
    else:
        # Here r,s != 0 and |r| != |s|. For a nontrivial zero with two
        # active coefficients, the larger reduced absolute base is >=2.
        # Pure single-exponential sequences have no zeros in this case.
        bound = max(abs(u1-s*u0), abs(r*u0-u1)).bit_length()-1
    even = odd = None
    cur, nxt = u0, u1
    for n in range(max(1, bound)+1):
        if n >= 2 and cur == 0:
            if n % 2:
                assert odd is None
                odd = n
            else:
                assert even is None
                even = n
        cur, nxt = nxt, p*nxt+q*cur
    return ZeroSet(*head, even, odd)


def direct_prefix(u0, u1, p, q, z, length):
    cur, nxt = u0, u1
    for n in range(length):
        assert z.contains(n) == (cur == 0), (u0, u1, p, q, z, n)
        cur, nxt = nxt, p*nxt+q*cur


def diagnostics():
    rng = random.Random(4109)
    for i in range(128):
        r,s = rng.choice([x for x in range(-8,9) if x]), rng.choice([x for x in range(-8,9) if x])
        while abs(r) == abs(s):
            s = rng.choice([x for x in range(-8,9) if x])
        n = rng.randrange(2,97)
        a,b = s**n, -r**n
        u0,u1 = a+b, a*r+b*s
        p,q = r+s, -r*s
        yield 'distinct', i, r,s,u0,u1,n
        yield 'distinct', i, r,s,-7*u0,-7*u1,n
        yield 'distinct', i, r,s,u1,p*u1+q*u0,n-1
        yield 'distinct', i, r,s,u0+1,u1,None
    for i in range(64):
        r = rng.choice([x for x in range(-8,9) if x])
        n = rng.randrange(2,97)
        u0,u1 = -n,r*(1-n)
        yield 'repeated', i, r,r,u0,u1,n
        yield 'repeated', i, r,r,-7*u0,-7*u1,n
        yield 'repeated', i, r,r,u1,2*r*u1-r*r*u0,n-1
        yield 'repeated', i, r,r,u0,u1+1,None


def kind(z):
    if z.even_tail == z.odd_tail == ALL:
        return 'both_infinite_tails'
    if z.even_tail == ALL or z.odd_tail == ALL:
        return 'one_infinite_tail'
    if z.at0 or z.at1 or z.even_tail is not None or z.odd_tail is not None:
        return 'finite_nonempty'
    return 'empty'


def replay():
    counts, outcomes, families = Counter(), Counter(), Counter()
    max_planted = 0
    for r,s in combinations_with_replacement(range(-8,9),2):
        p,q = r+s,-r*s
        assert roots(p,q) == (s,r)
        for u0,u1 in product(range(-8,9),repeat=2):
            z = solve(u0,u1,p,q)
            assert z.valid()
            assert z == recurrence_oracle(u0,u1,p,q,r,s), (r,s,u0,u1,z)
            direct_prefix(u0,u1,p,q,z,16)
            counts['exhaustive'] += 1
            counts['prefix_checks'] += 16
            outcomes[kind(z)] += 1
            family = ('zero_root' if r*s==0 else 'repeated_nonzero' if r==s else
                      'opposite_roots' if r==-s else 'distinct_unequal_magnitude')
            families[family] += 1
    for family,i,r,s,u0,u1,n in diagnostics():
        p,q = r+s,-r*s
        z = solve(u0,u1,p,q)
        assert z.valid() and z == recurrence_oracle(u0,u1,p,q,r,s), (family,i,r,s,u0,u1,z)
        direct_prefix(u0,u1,p,q,z,100)
        if n is not None:
            assert z.contains(n), (family,i,n,z)
            max_planted = max(max_planted,n)
            counts['planted_or_transport_checks'] += 1
        counts[family+'_diagnostic'] += 1
        counts['prefix_checks'] += 100
        outcomes[kind(z)] += 1
    # Independently enumerate attainable polynomials in the tested box.
    # Any integer roots in this box must have |r| <= 1+max(|p|,|q|) <= 17.
    attainable = {(r+s,-r*s) for r,s in product(range(-17,18),repeat=2)}
    for p,q in product(range(-16,17),repeat=2):
        try:
            r,s = roots(p,q)
        except UnsupportedRoots:
            assert (p,q) not in attainable
            counts['unsupported_rejected'] += 1
        else:
            assert (p,q) in attainable and r+s==p and -r*s==q
            counts['supported_root_discovery'] += 1
    for args in [(True,0,1,1),(0,False,1,1),(0,0,1.0,1),(0,0,1,None)]:
        try:
            solve(*args)
        except ValueError:
            counts['invalid_inputs_rejected'] += 1
        else:
            raise AssertionError(args)
    return {'schema':'alpoge41-skolem-split-integer-v1','counts':dict(counts),
            'exhaustive_families':dict(families),'outcomes':dict(outcomes),
            'public_diagnostic_roots':192,'max_planted_or_transported_index':max_planted,
            'confirmation_access':0,'scope':'order-two integer recurrences with split integer characteristic roots; diagnostic replay, no Lean proof'}


if __name__ == '__main__':
    print(json.dumps(replay(), sort_keys=True, indent=2))
