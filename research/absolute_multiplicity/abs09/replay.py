"""ABS-09: exact boundary quotient norms, residue classes and jets (stdlib)."""
import hashlib
import json
from fractions import Fraction
from math import comb, gcd, isqrt, prod

LIMIT = 256
RANKS = (4, 5, 8)


def excess(n):
    m, r, p = n, 1, 2
    while p*p <= m:
        if m % p == 0:
            r *= p
            while m % p == 0:
                m //= p
        p += 1
    return n//(r*m)


def balanced(t,k):
    q,r=divmod(t,k)
    return (q,)*(k-r)+(q+1,)*r


def qnorm(x,y,s,k):
    t=s-x-y
    q,r=divmod(t,k)
    return x*x+y*y+(k-r)*q*q+r*(q+1)**2


def evaluate(g,a,b):
    d=len(g)-1
    return sum((-1)**(d-i)*v*a**i*b**(d-i) for i,v in enumerate(g))


def residues(a,b,c,d,T):
    def solve(u,m):
        return (T*pow(u,-1,m))%m if m>1 else 0
    return solve((-1)**d*b**d,a),solve(a**d,b),solve(a**d,c)


def near(r,m,t):
    q=(t-r)//m
    return min((r+q*m,r+(q+1)*m),key=lambda x:(abs(x-t),x))


def minimum(a,b,c,d,T):
    x0,y0,s0=residues(a,b,c,d,T)
    k=d-1
    x,y=near(x0,a,0),near(y0,b,0)
    s=near(s0,c,x+y)
    best,w=qnorm(x,y,s,k),(x,y,s)
    B=isqrt(best)
    for x in range(-B+(x0+B)%a,B+1,a):
        if x*x>best:
            continue
        bnd=isqrt(best-x*x)
        for y in range(-bnd+(y0+bnd)%b,bnd+1,b):
            s=near(s0,c,x+y)
            Q=qnorm(x,y,s,k)
            if Q<best:
                best,w=Q,(x,y,s)
    return best,w


def brute(a,b,c,n,T,bound):
    best=bound
    def visit(g,rem):
        nonlocal best
        if len(g)==n:
            if evaluate(g,a,b)%(a*b*c)==T%(a*b*c):
                best=min(best,sum(x*x for x in g))
            return
        B=isqrt(rem)
        for x in range(-B,B+1):
            visit(g+(x,),rem-x*x)
    visit((),bound)
    return best


def jet_matrix(h):
    d=3*h-1
    return [[int(i==j) for i in range(d+1)] for j in range(h)]+\
        [[int(d-i==j) for i in range(d+1)] for j in range(h)]+\
        [[comb(d-i,j)*(-1)**(d-i-j) if d-i>=j else 0 for i in range(d+1)] for j in range(h)]


def determinant(A):
    A=[row[:] for row in A]; n=len(A); prev=sign=1
    for i in range(n-1):
        if A[i][i]==0:
            j=next(j for j in range(i+1,n) if A[j][i])
            A[i],A[j]=A[j],A[i]; sign=-sign
        p=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                t=A[j][k]*p-A[j][i]*A[i][k]
                assert t%prev==0
                A[j][k]=t//prev
            A[j][i]=0
        prev=p
    return sign*A[-1][-1]


def inverse(A):
    n=len(A)
    B=[[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)]
       for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if B[j][i])
        B[i],B[j]=B[j],B[i]
        p=B[i][i]; B[i]=[v/p for v in B[i]]
        for j in range(n):
            if i!=j:
                t=B[j][i]; B[j]=[x-t*y for x,y in zip(B[j],B[i])]
    C=[row[n:] for row in B]
    assert all(v.denominator==1 for row in C for v in row)
    return [[int(v) for v in row] for row in C]


def matvec(A,v):
    return [sum(x*y for x,y in zip(row,v)) for row in A]


def factors(n):
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            e+=1; n//=p
        if e:
            yield p,e
        p+=1
    if n>1:
        yield n,1


def jet_moduli(n,h):
    fs=list(factors(n))
    return [prod(p**max(0,h*(e-1)-j*e) for p,e in fs) for j in range(h)]


def jet_lift(A,C,v,a,b):
    f=matvec(C,v); d=len(f)-1
    assert matvec(A,f)==v
    return sum(f[i]*a**i*b**(d-i) for i in range(d+1))


def main():
    ex={n:excess(n) for n in range(1,LIMIT+1)}
    stats={n:dict(classes=0,rounding_checks=0,crt_checks=0,kernel_checks=0,
                  brute_checks=0,all_residues_small=0,nonzero_rounding=0,
                  max_minimum=0,max_rounding_numerator=0) for n in RANKS}
    digest=hashlib.sha256(); triples=0
    for c in range(2,LIMIT+1):
        for a in range(1,c//2+1):
            b=c-a
            if gcd(a,b)!=1:
                continue
            N=a*b*c; M=ex[a]*ex[b]*ex[c]; R=N//M
            for n in RANKS:
                d=n-1; k=n-2; st=stats[n]
                Q,(x,y,s)=minimum(a,b,c,d,M)
                g=(x,)+balanced(s-x-y,k)+(y,)
                assert Q==sum(v*v for v in g)
                assert x%ex[a]==y%ex[b]==s%ex[c]==0
                E=evaluate(g,a,b)
                assert E%N==M and gcd(E,N)==M
                assert (E-(-1)**d*x*b**d)%a==0
                assert (E-y*a**d)%b==0 and (E-s*a**d)%c==0
                st['crt_checks']+=3
                t=s-x-y; r=t%k
                loss=k*Q-k*(x*x+y*y)-t*t
                assert loss==r*(k-r) and 4*loss<=k*k
                st['rounding_checks']+=1
                st['nonzero_rounding']+=loss!=0
                st['max_rounding_numerator']=max(st['max_rounding_numerator'],loss)
                # Two adjacent interior signed coordinates changed oppositely.
                z=list(g); z[1]+=1; z[2]-=1
                diff=evaluate(z,a,b)-E
                assert diff!=0 and diff%N==0 and sum(z)==s
                st['kernel_checks']+=1
                if (n<=5 and c<=8) or (n==8 and c<=4):
                    assert brute(a,b,c,n,M,Q)==Q
                    st['brute_checks']+=1
                if c<=12:
                    for j in range(R):
                        u,v,w=residues(a,b,c,d,j*M)
                        assert u%ex[a]==v%ex[b]==w%ex[c]==0
                        z=(u,)+balanced(w-u-v,k)+(v,)
                        assert evaluate(z,a,b)%N==j*M
                        st['all_residues_small']+=1
                st['classes']+=1
                st['max_minimum']=max(st['max_minimum'],Q)
                digest.update((json.dumps([a,b,c,n,M,Q,x,y,s,loss],separators=(',',':'))+'\n').encode())
            triples+=1
    jets=[]
    for h in range(1,5):
        A=jet_matrix(h); det=determinant(A); assert abs(det)==1
        C=inverse(A)
        d0=3*h-1
        charge_strict=0; max_charge_bits=0; residue_checks=0
        # Kernel generator (AB(A+B))^h, multiplied by A or B.
        # At the mark these span N^h times the ideal (a,b)=Z.
        checks=0
        for c in range(2,33):
            for a in range(1,c//2+1):
                b=c-a
                if gcd(a,b)!=1:
                    continue
                N=a*b*c; d=3*h+1
                M=ex[a]*ex[b]*ex[c]; T=M**h
                mods=jet_moduli(a,h)+jet_moduli(b,h)+jet_moduli(c,h)
                index=prod(mods)
                assert index%T==0
                charge_strict+=index>T
                max_charge_bits=max(max_charge_bits,index.bit_length())
                v=[m*((i+a+2*b)%7-3) for i,m in enumerate(mods)]
                assert jet_lift(A,C,v,a,b)%T==0
                v=[0]*(3*h)
                for i,(unit,m) in enumerate(((b**d0,a**h),(a**d0,b**h),(a**d0,c**h))):
                    v[i*h]=(T*pow(unit,-1,m))%m if m>1 else 0
                assert all(x%m==0 for x,m in zip(v,mods))
                assert jet_lift(A,C,v,a,b)%N**h==T
                residue_checks+=2
                f=[0]*(d+1)
                for i in range(h+1):
                    f[h+i+1]=comb(h,i)
                assert all(f[j]==0 and f[d-j]==0 for j in range(h))
                assert all(sum(f[i]*comb(d-i,j)*(-1)**(d-i-j) for i in range(d-j+1))==0 for j in range(h))
                assert sum(f[i]*a**i*b**(d-i) for i in range(d+1))==N**h*a
                assert gcd(N**h*a,N**h*b)==N**h
                checks+=1
        jets.append(dict(order=h,det=det,kernel_checks=checks,
                         charged_residue_checks=residue_checks,charge_strict=charge_strict,
                         max_charge_bits=max_charge_bits))
    print(json.dumps(dict(limit=LIMIT,triples=triples,ranks=stats,jets=jets,row_sha256=digest.hexdigest()),sort_keys=True))


if __name__=='__main__':
    main()
