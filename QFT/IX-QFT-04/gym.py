import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
import numpy as np, time, json, resource, sys
from scipy.stats import qmc
from scipy.special import ndtri
from numba import njit
from pathlib import Path
R=Path(__file__).parent/'receipts'; R.mkdir(exist_ok=True)
OBS=['x/2','p/2','x^2/4','p^2/4','p^3/8','cos(x)','sin(x)']
@njit(cache=True)
def force(x,l,J):
    n=len(x); f=np.empty(n)
    for k in range(n):
        f[k]=-x[k]-l*x[k]**3
        if k>0: f[k]-=J*x[k-1]
        if k<n-1: f[k]-=J*x[k+1]
    return f
@njit(cache=True)
def path(x,p,t,dt,l,J):
    steps=max(1,int(np.ceil(t/dt))); h=t/steps
    X=np.empty((steps+1,len(x))); X[0]=x
    x=x.copy(); p=p.copy(); f=force(x,l,J)
    for k in range(steps):
        p+=h/2*f; x+=h*p; f=force(x,l,J); p+=h/2*f; X[k+1]=x
    return X,p,h
@njit(cache=True)
def obs(x,p):
    return np.array([x/2,p/2,x*x/4,p*p/4,p**3/8,np.cos(x),np.sin(x)])
@njit(cache=True)
def kick(dx,dp,x,h,l,J):
    n=len(x)
    for k in range(n):
        a=dx[0,k]; b=dx[1,k]
        f1=-1-3*l*x[k]**2; f2=-6*l*x[k]; f3=-6*l
        for r in range(3):
            v=f1*dx[r,k]
            if k>0: v-=J*dx[r,k-1]
            if k<n-1: v-=J*dx[r,k+1]
            if r==1: v+=f2*a*a
            if r==2: v+=3*f2*a*b+f3*a*a*a
            dp[r,k]+=h*v
@njit(cache=True)
def jet(X,p,h,l,J,i,j):
    n=len(p); dx=np.zeros((3,n)); dp=np.zeros((3,n)); dp[0,i]=1.
    for k in range(len(X)-1):
        kick(dx,dp,X[k],h/2,l,J); dx+=h*dp; kick(dx,dp,X[k+1],h/2,l,J)
    x=X[-1,j]; v=p[j]; a,b,c=dx[:,j]; d,e,f=dp[:,j]
    return np.array([c/2,f/2,(2*x*c+6*a*b)/4,(2*v*f+6*d*e)/4,(3*v*v*f+18*v*d*e+6*d**3)/8,-np.sin(x)*c-3*np.cos(x)*a*b+np.sin(x)*a**3,np.cos(x)*c-3*np.sin(x)*a*b-np.cos(x)*a**3])
@njit(cache=True)
def run(x0,p0,u,t,dt,l,J,j,sites):
    m=len(u); base=np.zeros((m,7)); term=np.zeros((m,len(sites),7))
    for k in range(m):
        X,p,h=path(x0[k],p0[k],t*u[k],dt,l,J); xs=X[-1]
        Y,pf,h=path(xs,p,t*(1-u[k]),dt,l,J); base[k]=obs(Y[-1,j],pf[j])
        for a in range(len(sites)):
            i=sites[a]; term[k,a]=t*l/4*xs[i]*jet(Y,pf,h,l,J,i,j)
    return base,term

def draw(n,m,seed):
    assert m&(m-1)==0
    j=n//2; offsets=np.arange(n)-j; order=np.argsort(np.abs(offsets)*2+(offsets>0)); z=qmc.Sobol(1+2*n,scramble=True,seed=seed).random_base2(int(np.log2(m)))
    x=np.empty((m,n)); p=x.copy(); g=ndtri(np.clip(z[:,1:],1e-15,1-1e-15))/np.sqrt(2)
    x[:,order]=g[:,0::2]; p[:,order]=g[:,1::2]
    x+=.2+1.3*np.exp(-offsets**2/2); p+=.1+.4*np.exp(-offsets**2/2)
    return np.ascontiguousarray(x),np.ascontiguousarray(p),z[:,0].copy()
def timed(x,p,u,t,dt,l,J,j,sites):
    start=time.perf_counter(); b,c=run(x,p,u,t,dt,l,J,j,np.asarray(sites,dtype=np.int64)); elapsed=time.perf_counter()-start
    return b.mean(0),c.mean(0),np.abs(c).mean(0),elapsed

def experiments(ns):
    x,p,u=draw(2,16,1); start=time.perf_counter(); run(x,p,u,1.,.05,.05,.2,1,np.arange(2)); compile_s=time.perf_counter()-start
    rows=[]; terms=[]; times=[]
    for n in ns:
      j=n//2
      for l,J,t in [(0.05,.15,2.),(.05,.15,4.),(.2,.4,2.),(.2,.4,4.)]:
        m=1024 if n<=4 else 256
        for seed in [101,202,303]:
          start=time.perf_counter(); x,p,u=draw(n,m,seed); sample_s=time.perf_counter()-start
          b,c,ac,full_s=timed(x,p,u,t,.05,l,J,j,np.arange(n)); full=b+c.sum(0)
          for i in range(n): terms.append(dict(n=n,l=l,J=J,t=t,seed=seed,offset=i-j,c=c[i].tolist(),abs_sample=ac[i].tolist()))
          for rad in [0,1,2,3,4]:
            mask=np.abs(np.arange(n)-j)<=rad
            lo=max(0,j-rad-2); hi=min(n,j+rad+3); sites=np.flatnonzero(mask[lo:hi]); reused=bool(lo==0 and hi==n and mask.all())
            if reused: bb,cc,local_s=b,c,full_s
            else: bb,cc,_,local_s=timed(np.ascontiguousarray(x[:,lo:hi]),np.ascontiguousarray(p[:,lo:hi]),u,t,.05,l,J,j-lo,sites)
            corr=bb+cc.sum(0); insert=b+c[mask].sum(0)
            rows.append(dict(n=n,l=l,J=J,t=t,seed=seed,m=m,R=rad,window=hi-lo,base=b.tolist(),full=full.tolist(),insert=insert.tolist(),local=corr.tolist(),local_base=bb.tolist(),omitted_abs_mean=ac[~mask].sum(0).tolist(),full_s=full_s,local_s=local_s,sample_s=sample_s,reused=reused))
          times.append(dict(n=n,l=l,J=J,t=t,seed=seed,m=m,full_s=full_s,sample_s=sample_s))
        print('completed',n,l,J,t,'full seconds',round(full_s,3),flush=True)
        (R/('main_'+str(ns[0])+'.json')).write_text(json.dumps(dict(observables=OBS,warmup_s=compile_s,rows=rows,terms=terms,times=times)))
    print('warmup',compile_s,'RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if __name__=='__main__': experiments([int(i) for i in sys.argv[1:]] or [2,4,8,16,32,64])
