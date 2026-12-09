"""ABS-07: rank-two arithmetic lattice, exact SVP and nondegenerate controls."""
import hashlib
import json
from itertools import product
from math import gcd, isqrt

LIMIT = 256


def radical(n):
    r, p = 1, 2
    while p*p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r*n


def q(w):
    u,v = w
    return u*u+v*v+(u+v)**2


def dot(w,z):
    u,v = w
    x,y = z
    return 2*u*x+2*v*y+u*y+v*x


def det(w,z):
    return w[0]*z[1]-w[1]*z[0]


def lin(x,y,i,j):
    return i*x[0]+j*y[0], i*x[1]+j*y[1]


def member(w,X,Y,Z):
    u,v = w
    return u % X == 0 and v % Y == 0 and (u+v) % Z == 0


def nondeg(w):
    u,v = w
    return u*v*(u+v) != 0


def primitive(w):
    return gcd(*w) == 1


def reduce_basis(x,y):
    while True:
        if q(y)<q(x):
            x,y=y,x
        A,E=q(x),dot(x,y)
        if 2*abs(E)<=A:
            return x,y
        y=lin(y,x,1,-((2*E+A)//(2*A)))


def exact_minima(X,Y,Z,x,y,mark):
    # Candidate upper bounds from short basis combinations and the marked pair.
    cand=[lin(x,y,i,j) for i,j in product(range(-2,3),repeat=2)]+[mark]
    best=[min(q(w) for w in cand if w!=(0,0)),
          min(q(w) for w in cand if nondeg(w)),
          min(q(w) for w in cand if nondeg(w) and primitive(w))]
    # Independent enumeration: Q >= max(u^2,v^2). Enumerate every
    # congruence class within the largest certified upper-bound box.
    B=isqrt(best[2])
    inv=pow(Y,-1,Z) if Z>1 else 0
    for i in range(-(B//X),B//X+1):
        u=i*X
        k=(-u*inv)%Z
        jmin=-(B//Y)
        jmax=B//Y
        start=jmin+(k-jmin)%Z
        for j in range(start,jmax+1,Z):
            w=(u,j*Y)
            if w==(0,0):
                continue
            Q=q(w)
            best[0]=min(best[0],Q)
            if nondeg(w):
                best[1]=min(best[1],Q)
                if primitive(w):
                    best[2]=min(best[2],Q)
    return best


def main():
    ex={n:n//radical(n) for n in range(1,LIMIT+1)}
    stats=dict(triples=0, determinant_checks=0, congruence_equivalence_checks=0,
               hermite_checks=0, independent_svp_checks=0,
               degenerate_only_shortest=0, nondegenerate_above_hermite=0,
               primitive_nondegenerate_above_hermite=0, mark_attains_primitive_min=0,
               split_strictly_worse=0, excess_collision_patterns=0)
    worst=(0,1,None)
    h=hashlib.sha256()
    groups={}
    for c in range(2,LIMIT+1):
        for a in range(1,c//2+1):
            b=c-a
            if gcd(a,b)!=1:
                continue
            X,Y,Z=ex[a],ex[b],ex[c]
            M=X*Y*Z
            k=(-X*pow(Y,-1,Z))%Z if Z>1 else 0
            x,y=(X,Y*k),(0,Y*Z)
            mark=(a,b)
            assert member(x,X,Y,Z) and member(y,X,Y,Z)
            assert member(mark,X,Y,Z) and primitive(mark)
            assert det(x,y)==M
            assert det(mark,x)%M==0 and det(mark,y)%M==0
            stats['determinant_checks']+=1
            for u,v in product(range(-3,4),repeat=2):
                assert member((u,v),X,Y,Z)==(det(mark,(u,v))%M==0)
                stats['congruence_equivalence_checks']+=1
            x,y=reduce_basis(x,y)
            A,B,E=q(x),q(y),dot(x,y)
            assert A<=B and 2*abs(E)<=A and abs(det(x,y))==M
            assert A*B-E*E==3*M*M and A<=2*M
            stats['hermite_checks']+=1
            S,N,P=exact_minima(X,Y,Z,x,y,mark)
            assert S==A and S<=N<=P<=q(mark)
            stats['independent_svp_checks']+=3
            stats['degenerate_only_shortest']+=N>S
            stats['nondegenerate_above_hermite']+=N>2*M
            stats['primitive_nondegenerate_above_hermite']+=P>2*M
            stats['mark_attains_primitive_min']+=P==q(mark)
            stats['split_strictly_worse']+=S<2*M*M
            if N*worst[1]>worst[0]*2*M:
                worst=(N,2*M,[a,b,c,X,Y,Z])
            groups[(X,Y,Z)]=groups.get((X,Y,Z),0)+1
            h.update((json.dumps([a,b,c,X,Y,Z,S,N,P],separators=(',',':'))+'\n').encode())
            stats['triples']+=1
    stats['excess_collision_patterns']=sum(n>1 for n in groups.values())
    stats['distinct_excess_patterns']=len(groups)
    stats['max_nondegenerate_to_hermite_ratio']=list(worst)
    # Explicit additive controls: b=2^(2^j)-1, using factored Fermat numbers.
    # For these six cases b is squarefree; X=Y=1, M=Z=c/2.
    ps=[3,5,17,257,65537,641,6700417]
    for p in ps:
        assert p>1 and all(p%d for d in range(2,isqrt(p)+1))
    controls=[]
    from math import prod
    for j in range(1,7):
        c=2**(2**j)
        b=c-1
        primes=ps[:j] if j<6 else ps
        assert prod(primes)==b and len(set(primes))==len(primes)
        Z=c//2
        # 2Q=3(u+v)^2+(u-v)^2, and any nondegenerate sum has magnitude >=Z.
        N=q((Z//2,Z//2))
        assert 2*N==3*Z*Z and member((Z//2,Z//2),1,1,Z)
        w=(1,1) if Z==2 else (Z//2-1,Z//2+1)
        assert primitive(w) and nondeg(w) and member(w,1,1,Z)
        assert q(w)==N+(0 if Z==2 else 2)
        controls.append([j,c,Z,2,N,q(w)])
    stats.update(limit=LIMIT, fermat_controls=controls,row_sha256=h.hexdigest())
    print(json.dumps(stats,sort_keys=True))


if __name__=='__main__':
    main()
