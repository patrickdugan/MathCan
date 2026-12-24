"""ABS-08: exact homogeneous boundary-evaluation lattice audit (stdlib)."""
import hashlib
import json
from math import gcd, isqrt, prod

LIMIT = 256
RANKS = (4, 5, 8)


def excess(n):
    r, m, p = 1, n, 2
    while p*p <= m:
        if m % p == 0:
            r *= p
            while m % p == 0:
                m //= p
        p += 1
    return n//(r*m)


def norm(g):
    return sum(v*v for v in g)


def member(g, X, Y, Z):
    return g[0] % X == 0 and g[-1] % Y == 0 and sum(g) % Z == 0


def active(g):
    return g[0] != 0 and g[-1] != 0 and sum(g) != 0


def evaluate(g, a, b):
    d = len(g)-1
    return sum((-1)**(d-i)*v*a**i*b**(d-i) for i,v in enumerate(g))


def balanced(s, k):
    q, r = divmod(s, k)
    return (q,)*(k-r)+(q+1,)*r


def candidate(n, x, y, Z):
    q = (x+y)//Z
    ts = {q, q+1, -1, 1}-{0}
    t = min(ts, key=lambda j:(abs(j*Z-x-y),j))*Z
    return (x,)+balanced(t-x-y,n-2)+(y,)


def active_min(n, X, Y, Z):
    w = candidate(n,X,Y,Z)
    best = norm(w)
    # By sign symmetry choose g[0]>0. Every better candidate has
    # both endpoints in the current norm ball. For fixed endpoints the
    # closest nonzero multiple and balanced interior minimize norm.
    for x in range(X,isqrt(best)+1,X):
        if x*x+Y*Y > best:
            break
        b = isqrt(best-x*x)
        for y in range(-(b//Y)*Y,b+1,Y):
            if y == 0 or x*x+y*y>best:
                continue
            v = candidate(n,x,y,Z)
            q = norm(v)
            if q < best:
                w,best=v,q
    assert active(w) and member(w,X,Y,Z)
    assert best >= X*X+Y*Y and n*best >= Z*Z
    return best,w


def brute_active(n,X,Y,Z,bound):
    # Independent enumeration in the complete coefficient norm ball.
    best=bound
    def visit(prefix,rem):
        nonlocal best
        if len(prefix)==n:
            if active(prefix) and member(prefix,X,Y,Z):
                best=min(best,norm(prefix))
            return
        step=X if not prefix else Y if len(prefix)==n-1 else 1
        lim=isqrt(rem)//step
        for i in range(-lim,lim+1):
            if i==0 and (not prefix or len(prefix)==n-1):
                continue
            v=i*step
            visit(prefix+(v,),rem-v*v)
    visit((),bound)
    return best


def basis(n,X,Y,Z):
    # Signed coefficients: first and last coordinates plus the total sum.
    x=[0]*n; x[0]=X; x[1]=-X
    y=[0]*n; y[-1]=Y; y[1]=-Y
    z=[0]*n; z[1]=Z
    out=[tuple(x),tuple(y),tuple(z)]
    for i in range(2,n-1):
        w=[0]*n; w[i]=1; w[1]=-1
        out.append(tuple(w))
    return out


def determinant(cols):
    # Fraction-free Bareiss elimination, with exact divisibility checks.
    A=[list(row) for row in zip(*cols)]
    n=len(A); sign=1; prev=1
    for i in range(n-1):
        if A[i][i]==0:
            j=next(j for j in range(i+1,n) if A[j][i])
            A[i],A[j]=A[j],A[i]; sign=-sign
        p=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                v=A[j][k]*p-A[j][i]*A[i][k]
                assert v%prev==0
                A[j][k]=v//prev
            A[j][i]=0
        prev=p
    return sign*A[-1][-1]


def main():
    ex={n:excess(n) for n in range(1,LIMIT+1)}
    stats={n:dict(basis_checks=0,cheap_evaluation_checks=0,active_min_checks=0,
                  brute_checks=0,active_exceeds_cube_bound=0,
                  active_exceeds_marked_min=0,marked_min_one=0,
                  max_active_squared=0,max_active_over_M=[0,1,None]) for n in RANKS}
    h=hashlib.sha256(); triples=0
    for c in range(2,LIMIT+1):
        for a in range(1,c//2+1):
            b=c-a
            if gcd(a,b)!=1:
                continue
            X,Y,Z=ex[a],ex[b],ex[c]; M=X*Y*Z
            for n in RANKS:
                s=stats[n]
                cols=basis(n,X,Y,Z)
                assert len(cols)==n and all(member(w,X,Y,Z) for w in cols)
                assert abs(determinant(cols))==M
                s['basis_checks']+=1
                # Interior monomial if Z=1; otherwise adjacent interior
                # monomials of positive coefficients give an exact zero at all boundaries.
                g=[0]*n
                g[1]=(-1)**(n-2)
                if Z>1:
                    g[2]=(-1)**(n-3)
                g=tuple(g); cheap=norm(g)
                assert member(g,X,Y,Z) and evaluate(g,a,b)>0
                assert cheap==(1 if Z==1 else 2)
                if Z>1:
                    assert sum(g)==0 and g[0]==g[-1]==0
                    for i in range(n):
                        e=tuple(int(i==j) for j in range(n))
                        assert not member(e,X,Y,Z)
                s['cheap_evaluation_checks']+=1
                s['marked_min_one']+=cheap==1
                best,w=active_min(n,X,Y,Z)
                s['active_min_checks']+=1
                s['active_exceeds_cube_bound']+=best**n > n**n*M*M
                s['active_exceeds_marked_min']+=best>cheap
                s['max_active_squared']=max(s['max_active_squared'],best)
                old=s['max_active_over_M']
                if best*old[1]>old[0]*M:
                    s['max_active_over_M']=[best,M,[a,b,c,X,Y,Z]]
                if (n<=5 and c<=12) or (n==8 and c<=6):
                    assert brute_active(n,X,Y,Z,best)==best
                    s['brute_checks']+=1
                h.update((json.dumps([a,b,c,n,X,Y,Z,cheap,best],separators=(',',':'))+'\n').encode())
            triples+=1
    # Six Fermat-product controls, squarefree b certified by prime factors.
    ps=[3,5,17,257,65537,641,6700417]
    assert all(p>1 and all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
    controls=[]
    for j in range(1,7):
        c=2**(2**j); Z=c//2
        assert prod(ps[:j] if j<6 else ps)==c-1
        for n in RANKS:
            g=balanced(Z,n); E=norm(g)
            assert sum(g)==Z and member(g,1,1,Z)
            # First n-1 successive squared minima =2; all independent
            # vectors cannot lie in the sum-zero kernel, so last is E.
            assert E>=2 and n*E>=Z*Z
            if Z>=n:
                assert active(g)
                A=E
            else:
                A,_=active_min(n,1,1,Z)
            controls.append([j,n,Z,[2]*(n-1)+[E],A])
    print(json.dumps(dict(limit=LIMIT,triples=triples,ranks=stats,
                          fermat_controls=controls,row_sha256=h.hexdigest()),sort_keys=True))


if __name__=='__main__':
    main()
