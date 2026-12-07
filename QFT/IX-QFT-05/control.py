from gym import *
from scipy.linalg import eigh_tridiagonal
from scipy.special import roots_legendre
from scipy.stats import t as student

def harmonic(n,J,j,sites,t):
    w,V=eigh_tridiagonal(np.ones(n),np.full(n-1,J)); w=np.sqrt(w); sites=np.asarray(sites)
    off=np.arange(n)-j; mx=.2+1.3*np.exp(-off**2/2); mp=.1+.4*np.exp(-off**2/2)
    C=np.cos(t*w); S=np.sin(t*w); v=V[j]
    ax=(v*C)@V.T; ap=(v*S/w)@V.T; bx=(-v*w*S)@V.T; bp=(v*C)@V.T
    ux=ax@mx+ap@mp; up=bx@mx+bp@mp; vx=(ax@ax+ap@ap)/2; vp=(bx@bx+bp@bp)/2
    ea=np.array([ux/2,up/2,(ux*ux+vx)/4,(up*up+vp)/4,(up**3+3*up*vp)/8,np.exp(-vx/2)*np.cos(ux),np.exp(-vx/2)*np.sin(ux)])
    def coeff(s):
        cs=np.cos(s[:,None]*w); ss=np.sin(s[:,None]*w); rem=(t-s)[:,None]*w
        a=(np.sin(rem)/w*v)@V[sites].T; b=(np.cos(rem)*v)@V[sites].T
        mu=(cs*(V.T@mx)+ss/w*(V.T@mp))@V[sites].T
        cov=.5*(cs*(V.T@ax)+ss/w*(V.T@ap))@V[sites].T
        return cs,ss,a,b,mu,cov
    def ref(order):
        q,weight=roots_legendre(order); _,_,a,b,mu,cov=coeff(t*(q+1)/2)
        e=(mu+1j*cov)*np.exp(1j*ux-vx/2); out=np.zeros((len(q),7));out[:,4]=(mu*6*b**3/8).sum(1);out[:,5]=(e.imag*a**3).sum(1);out[:,6]=(-e.real*a**3).sum(1)
        return (weight/2)@out
    er=ref(48); err=float(np.max(abs(er-ref(24))))
    def evaluate(x,p,u,l):
        xf=x@ax+p@ap; pf=x@bx+p@bp; o=np.column_stack([xf/2,pf/2,xf**2/4,pf**2/4,pf**3/8,np.cos(xf),np.sin(xf)])
        cs,ss,a,b,_,_=coeff(t*u); xs=((x@V)*cs+(p@V)*ss/w)@V[sites].T
        r=np.zeros_like(o);r[:,4]=(xs*6*b**3/8).sum(1);r[:,5]=(xs*a**3).sum(1)*np.sin(xf);r[:,6]=-(xs*a**3).sum(1)*np.cos(xf)
        return o,r*l*t/4,ea,er*l*t/4
    return evaluate,err

def one(x,p,u,l,J,t,dt,j,sites,use_cv=True):
    st=time.perf_counter(); b,c=run(x,p,u,t,dt,l,J,j,np.asarray(sites,dtype=np.int64));c=c.sum(1); raw=(b+c).mean(0); base=b.mean(0); corr=c.mean(0); cv=raw; cb=base; cc=corr; quad=0.
    if use_cv:
        h,quad=harmonic(x.shape[1],J,j,sites,t); o,r,eo,er=h(x,p,u,l); cb=(b-o).mean(0)+eo;cc=(c-r).mean(0)+er;cv=cb+cc
    return dict(raw=raw.tolist(),cv=cv.tolist(),base=base.tolist(),corr=corr.tolist(),cv_base=cb.tolist(),cv_corr=cc.tolist(),seconds=time.perf_counter()-st,quad_diff=quad)

def run_cv():
    x,p,u=draw(3,16,1);run(x,p,u,1.,.05,.05,.15,1,np.arange(3)); rows=[]
    for n,l,J,t in [(9,.025,.15,2.),(9,.05,.15,4.),(9,.2,.4,4.),(13,.2,.4,8.),(9,0.,.4,4.)]:
      j=n//2;sites=np.flatnonzero(abs(np.arange(n)-j)<=2)
      for seed in range(4300,4308):
        x,p,u=draw(n,1024,seed);q=one(x,p,u,l,J,t,.025,j,sites);q.update(n=n,l=l,J=J,t=t,seed=seed,m=len(u));rows.append(q)
      (R/'cv.json').write_text(json.dumps(rows,indent=2)); g=rows[-8:]
      def s(k):return float(np.max(np.std([a[k] for a in g],axis=0,ddof=1)))
      print(n,l,J,t,'raw/cv',s('raw'),s('cv'),'corr',s('corr'),s('cv_corr'),flush=True)
if __name__=='__main__':run_cv()
