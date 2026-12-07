from gym import *
from scipy.linalg import expm
from scipy.stats import t as student_t

def analytic(n,t,J):
    j=n//2;off=np.arange(n)-j;K=np.eye(n)+J*(np.eye(n,k=1)+np.eye(n,k=-1));F=np.block([[np.zeros((n,n)),np.eye(n)],[-K,np.zeros((n,n))]]);S=expm(t*F);mu=S@np.r_[.2+1.3*np.exp(-off**2/2),.1+.4*np.exp(-off**2/2)];V=S@S.T/2;x,p=mu[j],mu[j+n];vx,vp=V[j,j],V[j+n,j+n]
    return np.array([x/2,p/2,(x*x+vx)/4,(p*p+vp)/4,(p**3+3*p*vp)/8,np.exp(-vx/2)*np.cos(x),np.exp(-vx/2)*np.sin(x)])

def fdcheck():
    rng=np.random.default_rng(781); rows=[]
    for n in [4,8]:
        for i in [n//2,n//2-1,0]:
            x=rng.normal(size=n);p=rng.normal(size=n);l=.2;J=.4;t=1.7;dt=.025;j=n//2;X,pf,h=path(x,p,t,dt,l,J);a=jet(X,pf,h,l,J,i,j)
            def f(e):
                q=p.copy();q[i]+=e;Y,y,_=path(x,q,t,dt,l,J);return obs(Y[-1,j],y[j])
            def fd(h):return (f(2*h)-2*f(h)+2*f(-h)-f(-2*h))/(2*h**3)
            d=(4*fd(.004)-fd(.008))/3
            rows.append(dict(n=n,i=i,j=j,error=float(np.max(abs(d-a))),exact=a.tolist(),finite_difference=d.tolist()))
    return rows

def run_audit():
    fd=fdcheck(); x,p,u=draw(8,128,47); b,c,ac,_=timed(x,p,u,4.,.05,.2,0.,4,np.arange(8)); offsite=float(np.max(abs(c[np.arange(8)!=4])));zero=float(np.max(abs(timed(x,p,u,4.,.05,0.,.4,4,np.arange(8))[1])))
    out=dict(fd=fd,uncoupled_offsite=offsite,harmonic_correction=zero,small=[],large=[],timing=[])
    def save(): (R/'audit.json').write_text(json.dumps(out,indent=2))
    save()
    for n in [2,4]:
      for l,J in [(.05,.15),(.2,.4),(0.,.4)]:
        for t in [2.,4.]:
          for seed in [710,720,730,740]:
            x,p,u=draw(n,8192,seed); b,c,ac,s=timed(x,p,u,t,.025,l,J,n//2,np.arange(n));
            q=dict(n=n,l=l,J=J,t=t,seed=seed,m=len(u),dt=.025,b=b.tolist(),c=c.sum(0).tolist(),seconds=s)
            if l==0:q['analytic']=analytic(n,t,J).tolist()
            out['small'].append(q)
          print('small',n,l,J,t,flush=True);save()
    for l,J,t in [(.05,.15,4.),(.2,.4,4.)]:
      for seed in [810,820,830,840]:
        n=64;j=n//2;m=1024;x,p,u=draw(n,m,seed); b,c,ac,s=timed(x,p,u,t,.025,l,J,j,np.arange(n));
        for rad in [1,2,3,4]:
            mask=abs(np.arange(n)-j)<=rad;lo=j-rad-2;hi=j+rad+3;bb,cc,_,ss=timed(x[:,lo:hi].copy(),p[:,lo:hi].copy(),u,t,.025,l,J,j-lo,np.flatnonzero(mask[lo:hi]));
            out['large'].append(dict(n=n,l=l,J=J,t=t,seed=seed,m=m,dt=.025,R=rad,base=b.tolist(),full=(b+c.sum(0)).tolist(),insert=(b+c[mask].sum(0)).tolist(),local=(bb+cc.sum(0)).tolist(),corr=c.sum(0).tolist(),full_s=s,local_s=ss))
        print('large',l,J,t,seed,flush=True);save()
    # Independent end-to-end full vs local solver: each generates its own samples. Only time compared here.
    for n in [8,16,32,64]:
      for seed in [901,902,903]:
        for arm in ['full','local']:
          w=n if arm=='full' else min(n,9);j=w//2;sites=np.arange(w) if arm=='full' else np.flatnonzero(abs(np.arange(w)-j)<=2)
          st=time.perf_counter();x,p,u=draw(w,512,seed);b,c,ac,s=timed(x,p,u,4.,.05,.2,.4,j,sites);elapsed=time.perf_counter()-st
          out['timing'].append(dict(n=n,arm=arm,window=w,seed=seed,wall=elapsed,solver_s=s))
      save()
    print('RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if __name__=='__main__':run_audit()
