"""Exact eventual signs for finite sums of integer polynomial-exponential terms.
Terms are (nonzero signed integer base, ascending integer coefficients).
Finite prefix admission is a term-count cap, not a bit-memory or time cap.
"""
from dataclasses import dataclass, replace
from itertools import combinations, product
from collections import Counter
import json
import random

from skolem_polynomial import add, affine, normalize, sign, value


def lanes(terms):
    grouped = [{}, {}]
    for r, p in terms:
        if type(r) is not int or r == 0:
            raise ValueError('nonzero integer base required')
        p = normalize(p)
        for j in (0, 1):
            b = r*r
            c = tuple(r**j*x for x in affine(p, 2, j))
            grouped[j][b] = add(grouped[j].get(b, ()), c)
    return tuple(tuple(sorted((b,p) for b,p in g.items() if p)) for g in grouped)


def parameters(lane):
    B, p = lane[-1]
    L, d = abs(p[-1]), len(p)-1
    h = max(1, (2*sum(map(abs,p[:-1]))+L-1)//L)
    if len(lane) == 1:
        return h, L, 0, 0, 0
    b = lane[-2][0]
    t = (b+B-b-1)//(B-b)  # ceil(b/(B-b))
    e = max(0, max(len(q)-1 for _,q in lane[:-1])-d)
    S = sum(abs(c) for _,q in lane[:-1] for c in q)
    return h,L,t,e,S


def strict_dyadic(L, m, C):
    # Test L*2**m > C without allocating an enormous shifted integer.
    a,b = L.bit_length()+m, C.bit_length()
    return a > b or (a == b and (L << m) > C)


def dominates(L,t,e,S,m):
    return m >= max(1,2*e) and strict_dyadic(L,m,2*S*(t*(m+1))**e)


@dataclass(frozen=True)
class Tail:
    start: int
    sign: int
    m: int = 0


def certify(lane):
    if not lane:
        return Tail(0,0)
    h,L,t,e,S = parameters(lane)
    s = sign(lane[-1][1][-1])
    if t == 0:
        return Tail(h,s)
    low = max(1,2*e)
    high = low
    while not dominates(L,t,e,S,high):
        high *= 2
    while low < high:
        mid = (low+high)//2
        if dominates(L,t,e,S,mid):
            high = mid
        else:
            low = mid+1
    return Tail(max(h,t*low),s,low)


def verify_tail(lane, c):
    """Validate a sufficient certificate, independently of threshold search."""
    if type(c) is not Tail or any(type(x) is not int for x in (c.start,c.sign,c.m)):
        return False
    if c.start < 0 or c.m < 0:
        return False
    if not lane:
        return c == Tail(0,0)
    h,L,t,e,S = parameters(lane)
    if c.sign != sign(lane[-1][1][-1]):
        return False
    if t == 0:
        return c == Tail(h,c.sign)
    return c.start == max(h,t*c.m) and dominates(L,t,e,S,c.m)


def evaluate(lane, k):
    return sum(value(p,k)*b**k for b,p in lane)


def solve(terms, prefix_cap=4096):
    if type(prefix_cap) is not int or prefix_cap < 0:
        raise ValueError('nonnegative integer prefix cap required')
    groups = lanes(terms)
    tails = tuple(certify(g) for g in groups)
    assert all(verify_tail(g,c) for g,c in zip(groups,tails))
    prefix = tuple(tuple(sign(evaluate(g,k)) for k in range(min(c.start,prefix_cap)))
                   for g,c in zip(groups,tails))
    complete = all(len(p)==c.start for p,c in zip(prefix,tails))
    known = [s for p in prefix for s in p]+[c.sign for c in tails]
    return {'tails':tails,'prefix':prefix,'complete':complete,
            'has_zero':True if 0 in known else False if complete else None,
            'nonnegative':False if -1 in known else True if complete else None,
            'ultimately_nonnegative':all(c.sign>=0 for c in tails)}


def original_sign(terms,n):
    return sign(sum(sum(c*n**i for i,c in enumerate(p))*r**n for r,p in terms))


def check_case(terms, counts, outcomes, cap=256):
    groups = lanes(terms)
    out = solve(terms,cap)
    counts['cases'] += 1
    outcomes['complete' if out['complete'] else 'prefix_unresolved'] += 1
    for j,(g,c,p) in enumerate(zip(groups,out['tails'],out['prefix'])):
        assert verify_tail(g,c)
        counts['tail_certificates'] += 1
        for bad in (replace(c,start=c.start+1),replace(c,sign=2),replace(c,m=-1)):
            assert not verify_tail(g,bad)
            counts['certificate_mutations_rejected'] += 1
        for k,s in enumerate(p):
            assert s == original_sign(terms,2*k+j)
            counts['direct_prefix_checks'] += 1
        if c.start <= 1024:
            for k in (c.start,c.start+1,c.start+2,c.start+9,2*c.start+17):
                assert c.sign == original_sign(terms,2*k+j), (terms,c,k)
                counts['direct_tail_checks'] += 1
        else:
            counts['large_tail_certificates_only'] += 1
    if out['complete']:
        # Independent full original-sequence prefix through both thresholds.
        end = 2*max(c.start for c in out['tails'])+2
        truth = [original_sign(terms,n) for n in range(end)]
        assert out['has_zero'] == (0 in truth)
        assert out['nonnegative'] == all(s>=0 for s in truth)
        assert out['ultimately_nonnegative'] == all(s>=0 for s in truth[-2:])
        counts['complete_decision_oracle_checks'] += 1
    return out


def replay():
    counts,outcomes = Counter(),Counter()
    coeffs = list(product(range(-1,2),repeat=2))
    for r,s in combinations((-3,-2,-1,1,2,3),2):
        for p,q in product(coeffs,repeat=2):
            check_case(((r,p),(s,q)),counts,outcomes)
            counts['grid_cases'] += 1
    rng = random.Random(4111)
    for _ in range(512):
        terms = tuple((rng.choice((-5,-3,-2,-1,1,2,3,5)),
                       tuple(rng.randrange(-8,9) for _ in range(rng.randrange(1,5))))
                      for _ in range(rng.randrange(0,6)))
        check_case(terms,counts,outcomes)
        counts['mixed_cases'] += 1
    for n in range(1,65):
        terms = ((3,(2**n,)),(2,(-3**n,)))
        out = check_case(terms,counts,outcomes)
        assert out['complete'] and out['has_zero']
        assert out['prefix'][n%2][n//2] == 0
        counts['planted_zero_cases'] += 1
    # Exact grouping/cancellation on one or both parities.
    for terms in [((2,(1,2)),(-2,(-1,-2)),(1,(0,))),
                  ((3,(4,)),(3,(-4,))), ((-2,(1,)),(2,(1,)),(1,(-1,)))]:
        check_case(terms,counts,outcomes)
        counts['cancellation_cases'] += 1
    # Huge close-base and polynomial-coefficient stress. Only the certificates
    # and short prefix are replayed; no powers at the certified tail index.
    largest = 0
    for i in (20,40,80,160):
        b = 2**i
        terms = ((b+1,(1,)),(b,(-1,0,1)),(-b,(0,-2)))
        out = check_case(terms,counts,outcomes,cap=8)
        assert not out['complete'] and out['ultimately_nonnegative']
        largest = max(largest,*(c.start for c in out['tails']))
        counts['huge_close_base_cases'] += 1
    # An unresolved positive-tail case must not be credited as globally positive
    # or zero-free merely because the checked prefix is positive.
    out = check_case(((3,(1,)),(2,(1,))),counts,outcomes,cap=0)
    assert not out['complete'] and out['has_zero'] is None and out['nonnegative'] is None
    counts['zero_budget_controls'] += 1
    for terms,cap in [(((0,(1,)),),1),(((True,(1,)),),1),(((2,(False,)),),1),((),-1)]:
        try:
            solve(terms,cap)
        except ValueError:
            counts['invalid_inputs_rejected'] += 1
        else:
            raise AssertionError((terms,cap))
    return {'schema':'alpoge41-mixed-dominance-v1','counts':dict(counts),
            'outcomes':dict(outcomes),'largest_stress_tail_lane_index':str(largest),
            'confirmation_access':0,'scope':'integer nonzero roots; exact eventual signs; finite prefix capped; no Lean certificate'}


if __name__ == '__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
