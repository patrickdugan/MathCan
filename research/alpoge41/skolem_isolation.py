"""Recursive sign isolation for integer exponential-polynomial sequences.
Exact integer and outward-rounded dyadic sign tests; abstain on budget exhaustion.
"""
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations, product
import json
import random

from skolem_polynomial import add, affine, append_run, check_runs, normalize, sign, value
from skolem_dominance import certify, lanes, original_sign, verify_tail


class Unresolved(Exception):
    pass


@dataclass
class Budget:
    queries: int = 20000
    exact_bits: int = 65536
    interval_bits: int = 2048
    multiplicity: int = 64
    stats: Counter = field(default_factory=Counter, init=False)

    def __post_init__(self):
        for v in (self.queries, self.exact_bits, self.interval_bits, self.multiplicity):
            if type(v) is not int or v < 0:
                raise ValueError('budget fields must be nonnegative integers')

    def tick(self):
        if self.stats['queries'] >= self.queries:
            raise Unresolved('query_budget')
        self.stats['queries'] += 1


def power_interval(b, B, k, bits):
    """Integers l,u enclosing 2**bits * (b/B)**k, for 0<b<=B."""
    S = 1 << bits
    if b == B or k == 0:
        return S, S
    l, u = b*S//B, (b*S+B-1)//B
    L = U = S
    while k:
        if k & 1:
            L, U = L*l//S, (U*u+S-1)//S
        k >>= 1
        if k:
            l, u = l*l//S, (u*u+S-1)//S
    return L, U


def sign_at(lane, k, budget):
    budget.tick()
    active = [(b, value(p,k)) for b,p in lane]
    active = [(b,c) for b,c in active if c]
    if not active or all(c>0 for _,c in active) or all(c<0 for _,c in active):
        budget.stats['same_sign'] += 1
        return sign(active[0][1]) if active else 0
    # Conservative bound on the unscaled sum's integer bit length.
    est = max(abs(c).bit_length()+k*b.bit_length() for b,c in active)+len(active).bit_length()
    if est <= budget.exact_bits:
        budget.stats['exact'] += 1
        return sign(sum(c*b**k for b,c in active))
    B = active[-1][0]
    bits = min(32,budget.interval_bits)
    while bits:
        budget.stats['interval_attempts'] += 1
        budget.stats['max_precision'] = max(budget.stats['max_precision'],bits)
        lo = hi = 0
        for b,c in active:
            l,u = power_interval(b,B,k,bits)
            lo += c*(l if c>0 else u)
            hi += c*(u if c>0 else l)
        if lo > 0 or hi < 0 or lo == hi == 0:
            budget.stats['interval'] += 1
            return 1 if lo>0 else -1 if hi<0 else 0
        if bits == budget.interval_bits:
            break
        bits = min(2*bits,budget.interval_bits)
    budget.stats['ambiguous_sign'] += 1
    raise Unresolved('sign_precision')


def difference(lane):
    B = lane[-1][0]
    out = []
    for b,p in lane:
        q = add(tuple(b*c for c in affine(p,1,1)),p,-B)
        if q:
            out.append((b,q))
    return tuple(out)


def finite_runs(lane, lo, hi, budget):
    if hi < lo:
        return []
    c = certify(lane)
    if not verify_tail(lane,c):
        raise ArithmeticError('invalid dominance certificate')
    if lo >= c.start:
        return [(lo,hi,c.sign)]
    right = min(hi,c.start-1)
    cache = {}
    def ev(k):
        if k not in cache:
            cache[k] = sign_at(lane,k,budget)
        return cache[k]
    out = []
    if lo == right:
        out.append((lo,right,ev(lo)))
    else:
        budget.stats['difference_nodes'] += 1
        D = difference(lane)
        for a,b,d in finite_runs(D,lo,right-1,budget):
            left = a+1 if out else a
            end = b+1
            if left > end:
                continue
            if d == 0:
                append_run(out,left,end,ev(left))
                continue
            def first(strict):
                def good(k):
                    s = d*ev(k)
                    return s>0 or (s==0 and not strict)
                if good(left):
                    return left
                if not good(end):
                    return end+1
                x,y = left+1,end
                while x<y:
                    m = (x+y)//2
                    if good(m):
                        y=m
                    else:
                        x=m+1
                return x
            z,p = first(False),first(True)
            append_run(out,left,z-1,-d)
            append_run(out,z,p-1,0)
            append_run(out,p,end,d)
    append_run(out,right+1,hi,c.sign)
    if out[0][0]!=lo or out[-1][1]!=hi:
        raise ArithmeticError('incomplete interval partition')
    return out


def solve(terms, budget=None):
    if budget is None:
        budget = Budget()
    groups = lanes(terms)
    result=[]
    for lane in groups:
        c = certify(lane)
        if not verify_tail(lane,c):
            raise ArithmeticError('invalid tail certificate')
        try:
            if sum(len(p) for _,p in lane)>budget.multiplicity:
                raise Unresolved('multiplicity_budget')
            runs = finite_runs(lane,0,c.start-1,budget)
            append_run(runs,c.start,None,c.sign)
            result.append({'runs':runs,'tail':c,'reason':None})
        except Unresolved as exc:
            result.append({'runs':None,'tail':c,'reason':str(exc)})
    known=[s for x in result for _,_,s in (x['runs'] or [(x['tail'].start,None,x['tail'].sign)])]
    complete=all(x['runs'] is not None for x in result)
    return {'lanes':result,'complete':complete,
            'has_zero':True if 0 in known else False if complete else None,
            'nonnegative':False if -1 in known else True if complete else None,
            'ultimately_nonnegative':all(x['tail'].sign>=0 for x in result)}


def independent_crossing(b):
    """Prove the crossing for (b+1)^n - 2*b^n, b>=2**20.
    log(1+1/b) via alternating Taylor bounds, log(2) via atanh series.
    All calculations here are exact fractions, independent of power_interval.
    """
    x=Fraction(1,b)
    lo=sum(((-1)**(i+1))*x**i/i for i in range(1,13))
    hi=lo+x**13/13
    a=Fraction(1,3)
    l2=sum(2*a**(2*i+1)/(2*i+1) for i in range(400))
    u2=l2+2*a**801/(1-a*a)
    L,U=l2/hi,u2/lo
    floor=L.numerator//L.denominator
    assert floor < L <= U < floor+1
    return floor+1


def expected_crossing_runs(n,j):
    k=max(0,(n-j+1)//2)
    return ([(0,k-1,-1)] if k else [])+[(k,None,1)]


def replay():
    counts=Counter(); stats=Counter(); max_precision=0
    def record(b):
        nonlocal max_precision
        max_precision=max(max_precision,b.stats['max_precision'])
        for k,v in b.stats.items():
            if k!='max_precision': stats[k]+=v
    # Exact rational enclosure checks including underflow and unit ratio.
    for B in range(1,9):
        for b,k,w in product(range(1,B+1),range(17),(1,3,8,16)):
            l,u=power_interval(b,B,k,w)
            num=(1<<w)*b**k; den=B**k
            assert 0<=l<=u<=1<<w and l*den<=num<=u*den
            counts['interval_enclosure_checks']+=1
    def small(terms):
        budget=Budget(); out=solve(terms,budget); record(budget)
        assert out['complete'], (terms,out)
        end=2*max(x['tail'].start for x in out['lanes'])+10
        truth=[original_sign(terms,n) for n in range(end)]
        for j,x in enumerate(out['lanes']):
            check_runs(x['runs'])
            # Expand all returned runs through the independently checked horizon.
            actual=[]
            for a,b,s in x['runs']:
                stop=(end+1-j)//2 if b is None else min(b+1,(end+1-j)//2)
                actual.extend([s]*max(0,stop-a))
            assert actual==truth[j::2], (terms,j,x,actual,truth[j::2])
        assert out['has_zero']==(0 in truth) and out['nonnegative']==all(s>=0 for s in truth)
        assert out['ultimately_nonnegative']==all(s>=0 for s in truth[-2:])
        counts['direct_original_checks']+=end
        counts['small_cases']+=1
    coeffs=list(product(range(-1,2),repeat=2))
    for r,s in combinations((-3,-2,-1,1,2,3),2):
        for p,q in product(coeffs,repeat=2): small(((r,p),(s,q)))
    rng=random.Random(4111)
    for _ in range(512):
        small(tuple((rng.choice((-5,-3,-2,-1,1,2,3,5)),tuple(rng.randrange(-8,9) for _ in range(rng.randrange(1,5)))) for _ in range(rng.randrange(0,6))))
    for n in range(1,65): small(((3,(2**n,)),(2,(-3**n,))))
    for terms in [((2,(1,2)),(-2,(-1,-2)),(1,(0,))),((3,(4,)),(3,(-4,))),((-2,(1,)),(2,(1,)),(1,(-1,)))]: small(terms)
    # Previous four huge-prefix cases: n=0 is a zero, all n>0 are positive.
    # For even n>=4 and odd n>=1 the coefficient on b**n is positive;
    # n=2 reduces to (b+1)^2-b^2>0.
    for i in (20,40,80,160):
        b=2**i; budget=Budget(); out=solve(((b+1,(1,)),(b,(-1,0,1)),(-b,(0,-2))),budget); record(budget)
        assert out['complete'], (i,out)
        assert out['lanes'][0]['runs']==[(0,0,0),(1,None,1)] and out['lanes'][1]['runs']==[(0,None,1)]
        counts['previous_huge_prefixes_closed']+=1
    small(((3,(1,)),(2,(1,))))  # former artificial zero-budget case with budget restored
    # New cases with actual huge crossings, both parities, independent rational logs.
    crossings={}
    for i in (20,40,80,160,512):
        b=2**i; n=independent_crossing(b); budget=Budget(); out=solve(((b+1,(1,)),(b,(-2,))),budget); record(budget)
        assert out['complete'], (i,out)
        for j,lane in enumerate(out['lanes']): assert lane['runs']==expected_crossing_runs(n,j), (i,j,n,lane)
        counts['huge_crossing_cases']+=1
        crossings[str(i)]=str(n)
    # Forced abstentions retain only the certified tails.
    for budget,reason in ((Budget(queries=0),'query_budget'),(Budget(exact_bits=0,interval_bits=1),'sign_precision'),(Budget(multiplicity=0),'multiplicity_budget')):
        out=solve(((2**160+1,(1,)),(2**160,(-2,))),budget); record(budget)
        assert not out['complete'] and any(x['reason']==reason for x in out['lanes']), (reason,out)
        assert out['has_zero'] is None and out['nonnegative'] is None and out['ultimately_nonnegative']
        counts['forced_abstentions']+=1
    return {'schema':'alpoge41-recursive-isolation-v1','counts':dict(counts),'oracle_stats':dict(stats),'max_interval_precision':max_precision,'crossings':crossings,'confirmation_access':0,'scope':'nonzero integer characteristic bases; budgeted exact sign isolation; no Lean certificate'}


if __name__=='__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
