"""Independent bounded replay of the Lean certificate admission predicates."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json


def sign(x):
    return (x > 0) - (x < 0)


def endpoint_check(values, s):
    if s == -1:
        return values[-1] < 0
    if s == 0:
        return values[0] == values[-1] == 0
    if s == 1:
        return values[0] > 0
    return False


def window_check(values, B, upward, s):
    if B <= 0 or not values:
        return False
    direction = 1 if upward else -1
    oriented = [direction*x for x in values]
    return (all(B*x <= y for x,y in zip(oriented,oriented[1:]))
            and endpoint_check(oriented,direction*s))


def product_check(S,l1,u1,l2,u2,L,U):
    return min(S,l1,u1,l2,u2,L,U)>=0 and S>0 and L*S<=l1*l2 and u1*u2<=U*S


def interval_check(l,u,s):
    return l<=u and ((s==-1 and u<0) or (s==0 and l==u==0) or (s==1 and l>0))


def replay():
    counts = Counter()
    for length in range(1,6):
        for values in product(range(-2,3),repeat=length):
            for B,up,s in product(range(1,4),(False,True),(-1,0,1)):
                ok = window_check(values,B,up,s)
                counts['window_candidates'] += 1
                if ok:
                    assert all(sign(x)==s for x in values)
                    counts['window_accepted'] += 1
                    counts['window_sign_checks'] += length
    # Actual exponential-polynomial windows, checked using direct integer terms.
    for a,b,r,t in product(range(-2,3),range(-2,3),(1,2,3),(1,2,3)):
        seq = [a*r**n+b*t**n for n in range(12)]
        B = max(r,t)
        for lo in range(12):
            for hi in range(lo,12):
                for up in (False,True):
                    s=sign(seq[lo])
                    counts['exponential_windows'] += 1
                    if window_check(seq[lo:hi+1],B,up,s):
                        assert all(sign(x)==s for x in seq[lo:hi+1])
                        counts['exponential_accepted'] += 1
    # Exact Fraction oracle for each rounded product, and inward mutations.
    ratios=[Fraction(x,d) for d in range(1,7) for x in range(d+1)]
    for S,x,y in product((1,2,4,8,16),ratios,ratios):
        sx,sy=S*x,S*y
        l1,u1=sx.numerator//sx.denominator,-((-sx.numerator)//sx.denominator)
        l2,u2=sy.numerator//sy.denominator,-((-sy.numerator)//sy.denominator)
        L,U=l1*l2//S,(u1*u2+S-1)//S
        assert product_check(S,l1,u1,l2,u2,L,U)
        assert L<=S*x*y<=U
        counts['rounded_products'] += 1
        assert not product_check(S,l1,u1,l2,u2,L+1,U)
        counts['inward_mutations_rejected'] += 1
        if U:
            assert not product_check(S,l1,u1,l2,u2,L,U-1)
            counts['inward_mutations_rejected'] += 1
    for l,u,s in product(range(-4,5),range(-4,5),(-1,0,1)):
        counts['interval_candidates']+=1
        if interval_check(l,u,s):
            assert all(sign(x)==s for x in range(l,u+1))
            counts['interval_accepted']+=1
    controls = [not window_check([1,-1,1],1,True,1),
                not window_check([-3,-2,-1],0,True,-1),
                not window_check([],1,True,-1),
                not interval_check(-1,1,0),
                not interval_check(1,-1,1),
                not product_check(0,0,0,0,0,0,0)]
    assert all(controls)
    counts['explicit_negative_controls']=len(controls)
    return {'schema':'alpoge41-certificate-core-v1','counts':dict(counts),
            'scope':'bounded reference predicate replay; no Lean execution or full solver proof trace',
            'confirmation_access':0}


if __name__=='__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
