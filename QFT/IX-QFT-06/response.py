from gym import *
@njit(cache=True)
def tangent(X,h,l,J,i):
    n=X.shape[1]; dx=np.zeros((3,n)); dp=np.zeros((3,n)); dp[0,i]=1.
    for k in range(len(X)-1):
        kick(dx,dp,X[k],h/2,l,J); dx+=h*dp; kick(dx,dp,X[k+1],h/2,l,J)
    return dx,dp
@njit(cache=True)
def derivatives(x,p,dx,dp,j):
    a,b,c=dx[:,j]; d,e,f=dp[:,j]; si=np.sin(x); co=np.cos(x)
    out=np.empty((4,7)); out[0]=obs(x,p)
    out[1]=np.array([a/2,d/2,x*a/2,p*d/2,3*p*p*d/8,-si*a,co*a])
    out[2]=np.array([b/2,e/2,(a*a+x*b)/2,(d*d+p*e)/2,(6*p*d*d+3*p*p*e)/8,-co*a*a-si*b,-si*a*a+co*b])
    out[3]=np.array([c/2,f/2,(2*x*c+6*a*b)/4,(2*p*f+6*d*e)/4,(3*p*p*f+18*p*d*e+6*d**3)/8,-si*c-3*co*a*b+si*a**3,co*c-3*si*a*b-co*a**3])
    return out
@njit(cache=True)
def score(x,p,mx,mp,dx,dp):
    q=x-mx; r=p-mp
    l1=-2*(np.dot(q,dx[0])+np.dot(r,dp[0])); l2=-2*(np.dot(dx[0],dx[0])+np.dot(dp[0],dp[0])+np.dot(q,dx[1])+np.dot(r,dp[1])); l3=-2*(3*np.dot(dx[0],dx[1])+3*np.dot(dp[0],dp[1])+np.dot(q,dx[2])+np.dot(r,dp[2]))
    return np.array([1.,l1,l2+l1*l1,l3+3*l1*l2+l1*l1*l1])
@njit(cache=True)
def estimates(x0,p0,u,t,dt,l,J,j,sites,mx,mp,mode,policy=np.zeros(4,dtype=np.int64)):
    # -1 = all orders, 0 = forward jet, 1..3 = fixed IBP, 4 = deterministic time split
    m=len(u); base=np.zeros((m,7)); out=np.zeros((m,4,7)); zero=np.zeros((m,3))
    for k in range(m):
        X,ps,h1=path(x0[k],p0[k],t*u[k],dt,l,J); xs=X[-1]; Y,pf,h2=path(xs,ps,t*(1-u[k]),dt,l,J); base[k]=obs(Y[-1,j],pf[j]); d=mode
        if mode==4: d=policy[min(len(policy)-1,int(u[k]*len(policy)))]
        for i in sites:
            fac=t*l/4*xs[i]
            if d==0:
                out[k,0]+=fac*jet(Y,pf,h2,l,J,i,j); continue
            if d!=3:
                dx,dp=tangent(Y,h2,l,J,i); a=derivatives(Y[-1,j],pf[j],dx,dp,j)
            else:
                a=np.zeros((4,7)); a[0]=base[k]
            bx,bp=tangent(X[::-1],-h1,l,J,i); sc=score(x0[k],p0[k],mx,mp,bx,bp)
            if d==-1:
                for r in range(4): out[k,r]+=fac*((-1.)**r)*sc[r]*a[3-r]
                zero[k]+=fac*sc[1:]
            else: out[k,0]+=fac*((-1.)**d)*sc[d]*a[3-d]
    return base,out,zero

def params(n):
    j=n//2; off=np.arange(n)-j
    return j,np.flatnonzero(abs(off)<=2),.2+1.3*np.exp(-off**2/2),.1+.4*np.exp(-off**2/2)
