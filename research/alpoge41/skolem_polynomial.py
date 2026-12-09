"""Exact sign runs for P(n) r^n + Q(n) (-r)^n, integer coefficients, r != 0.
Coefficients are ascending; runs are inclusive (lo, hi, sign), hi=None for infinity.
Parity-lane coordinates are k >= 0 with n=2*k+j. Standard library only.
"""
from itertools import product
from math import comb
import json
import random


def normalize(p):
    p = tuple(p)
    if any(type(c) is not int for c in p):
        raise ValueError('integer coefficients required')
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def value(p, n):
    v = 0
    for c in reversed(p):
        v = v*n+c
    return v


def sign(x):
    return (x > 0)-(x < 0)


def add(p, q, scale=1):
    return normalize((p[i] if i < len(p) else 0)+scale*(q[i] if i < len(q) else 0)
                     for i in range(max(len(p),len(q))))


def affine(p, a, b):
    return normalize(sum(p[i]*comb(i,j)*a**j*b**(i-j) for i in range(j,len(p)))
                     for j in range(len(p)))


def delta(p):
    return add(affine(p,1,1),p,-1)


def bound(p):
    if len(p) < 2:
        return 0
    m, lead = max(map(abs,p[:-1])), abs(p[-1])
    return 1+(m+lead-1)//lead


def append_run(out, lo, hi, s):
    if hi is not None and lo > hi:
        return
    if out:
        a,b,t = out[-1]
        assert b is not None and lo == b+1, (out,lo,hi,s)
        if t == s:
            out[-1] = (a,hi,s)
            return
    out.append((lo,hi,s))


def finite_runs(p, lo, hi, stats):
    """Partition integer interval exactly by induction on degree via forward differences."""
    if lo > hi:
        return []
    cache = {}
    def ev(n):
        if n not in cache:
            cache[n] = value(p,n)
            stats[0] += 1
        return cache[n]
    if len(p) <= 1 or lo == hi:
        return [(lo,hi,sign(ev(lo)))]
    out = []
    for a,b,direction in finite_runs(delta(p),lo,hi-1,stats):
        # Delta signs on [a,b] give monotonicity on vertices [a,b+1].
        # Assign the shared vertex to the preceding interval only.
        left, right = (a if not out else a+1), b+1
        if left > right:
            continue
        if direction == 0:
            append_run(out,left,right,sign(ev(left)))
            continue
        def first(strict):
            x,y = left,right+1
            while x < y:
                m = (x+y)//2
                z = direction*ev(m)
                if z > 0 or (not strict and z == 0):
                    y = m
                else:
                    x = m+1
            return x
        nonnegative, positive = first(False), first(True)
        append_run(out,left,nonnegative-1,-direction)
        append_run(out,nonnegative,positive-1,0)
        append_run(out,positive,right,direction)
    assert out[0][0] == lo and out[-1][1] == hi
    return out


def polynomial_runs(p, stats=None):
    p = normalize(p)
    if stats is None:
        stats = [0]
    if not p:
        return [(0,None,0)]
    B = bound(p)
    out = finite_runs(p,0,B,stats)
    append_run(out,B+1,None,sign(p[-1]))
    return out


def solve(p,q,r,stats=None):
    if type(r) is not int or r == 0:
        raise ValueError('nonzero integer base required')
    p,q = normalize(p),normalize(q)
    even = polynomial_runs(affine(add(p,q),2,0),stats)
    odd = polynomial_runs(affine(add(p,q,-1),2,1),stats)
    if r < 0:
        odd = [(a,b,-s) for a,b,s in odd]
    return even,odd


def run_sign(runs,n):
    for a,b,s in runs:
        if n >= a and (b is None or n <= b):
            return s
    raise AssertionError((runs,n))


def classify(lanes):
    return {'has_zero':any(s==0 for lane in lanes for _,_,s in lane),
            'positive':all(s>=0 for lane in lanes for _,_,s in lane),
            'ultimately_positive':all(lane[-1][2]>=0 for lane in lanes)}


def mul(p,q):
    if not p or not q:
        return ()
    out = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return normalize(out)


def check_runs(runs):
    assert runs[0][0]==0 and runs[-1][1] is None
    for a,b,s in runs:
        assert s in (-1,0,1) and (b is None or a<=b)
    for (_,b,s),(c,_,t) in zip(runs,runs[1:]):
        assert b is not None and c==b+1 and s!=t


def replay():
    counts = dict(polynomials=0,polynomial_points=0,parity_cases=0,parity_points=0,
                  large_factored_cases=0,large_factored_points=0,invalid_inputs=0)
    calls = [0]
    for coeff in product(range(-2,3),repeat=5):
        p = normalize(coeff)
        runs = polynomial_runs(p,calls)
        check_runs(runs)
        for n in range(bound(p)+3):
            # Independent evaluation in the monomial basis, including past bound.
            assert run_sign(runs,n)==sign(sum(c*n**i for i,c in enumerate(coeff)))
            counts['polynomial_points'] += 1
        counts['polynomials'] += 1
    polys = list(product(range(-1,2),repeat=3))
    for p,q,r in product(polys,polys,(-3,2)):
        lanes = solve(p,q,r,calls)
        for lane in lanes:
            check_runs(lane)
        truth = []
        # All roots of the parity polynomials lie inside this prefix (bound checked).
        assert max(bound(affine(add(p,q),2,0)),bound(affine(add(p,q,-1),2,1))) < 15
        for n in range(32):
            t = sign(sum(c*n**i for i,c in enumerate(p))*r**n+
                     sum(c*n**i for i,c in enumerate(q))*(-r)**n)
            truth.append(t)
            assert run_sign(lanes[n%2],n//2)==t
            counts['parity_points'] += 1
        assert classify(lanes)==dict(has_zero=0 in truth,positive=min(truth)>=0,
                                     ultimately_positive=min(truth[-2:])>=0)
        counts['parity_cases'] += 1
    rng = random.Random(4110)
    largest = 0
    max_calls = 0
    for i in range(128):
        roots = [10**40+rng.randrange(1000) for _ in range(1+i%5)]
        roots += [0,-rng.randrange(1,20)]
        p = (1,0,1)  # Strictly positive factor.
        for a in roots:
            p = mul(p,(-a,1))
        if i%2:
            p = tuple(-c for c in p)
        local = [0]
        runs = polynomial_runs(p,local)
        check_runs(runs)
        zeros = [(a,b) for a,b,s in runs if s==0]
        expected = []
        for a in sorted(set(x for x in roots if x>=0)):
            if expected and expected[-1][1]+1==a:
                expected[-1] = (expected[-1][0],a)
            else:
                expected.append((a,a))
        assert zeros==expected
        points = {0,1,10**41}
        for a in roots:
            points.update(x for x in (a-1,a,a+1) if x>=0)
        for a,b,_ in runs:
            points.add(a)
            if b is not None:
                points.update((b,(a+b)//2))
        for n in points:
            oracle = (-1 if i%2 else 1)
            for a in roots:
                oracle *= sign(n-a)
            assert run_sign(runs,n)==oracle
            counts['large_factored_points'] += 1
        largest = max(largest,max(roots))
        max_calls = max(max_calls,local[0])
        calls[0] += local[0]
        counts['large_factored_cases'] += 1
    for p,q,r in [((True,),(),1),((1.5,),(),1),((),(),0),((),(),False)]:
        try:
            solve(p,q,r)
        except ValueError:
            counts['invalid_inputs'] += 1
        else:
            raise AssertionError((p,q,r))
    return {'schema':'alpoge41-polynomial-sign-v1','counts':counts,
            'largest_planted_root':str(largest),'max_large_case_horner_calls':max_calls,
            'total_horner_calls':calls[0],'confirmation_access':0,
            'scope':'equal-absolute-value nonzero integer roots with polynomial coefficients; nonnegative and ultimately nonnegative decisions; no Lean certificate'}


if __name__=='__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
