from gym import *
from scipy.integrate import solve_ivp
from scipy.special import roots_legendre

class Gaussian:
    def __init__(self,n,l,J,j,t,tol=1e-10):
        self.n,self.l,self.J,self.j,self.t=n,l,J,j,t
        d=2*n; self.d=d; off=np.arange(n)-j
        self.mu0=np.r_[.2+1.3*np.exp(-off**2/2),.1+.4*np.exp(-off**2/2)]
        K=np.diag(np.full(n-1,J),1)+np.diag(np.full(n-1,J),-1)
        def rhs(s,y):
            mu=y[:d]; S=y[d:].reshape(d,d); x=mu[:n]; v=.5*np.sum(S[:n]**2,axis=1)
            omega=1+3*l*(x*x+v)
            dm=np.r_[mu[n:],-x-l*(x**3+3*x*v)-K@x]
            DS=np.vstack((S[n:],-omega[:,None]*S[:n]-K@S[:n]))
            return np.r_[dm,DS.ravel()]
        self.sol=solve_ivp(rhs,(0,t),np.r_[self.mu0,np.eye(d).ravel()],rtol=tol,atol=tol/20,method='DOP853',dense_output=True)
        assert self.sol.success
        self.mu,self.S=self.at(np.array([t])); self.mu=self.mu[0]; self.S=self.S[0]
        self.ax=self.S[j];self.ap=self.S[n+j];self.ux=self.mu[j];self.up=self.mu[n+j];self.vx=.5*self.ax@self.ax;self.vp=.5*self.ap@self.ap
        x,p,v,w=self.ux,self.up,self.vx,self.vp
        self.eo=np.array([x/2,p/2,(x*x+v)/4,(p*p+w)/4,(p**3+3*p*w)/8,np.exp(-v/2)*np.cos(x),np.exp(-v/2)*np.sin(x)])
        self.symplectic=np.block([[np.zeros((n,n)),np.eye(n)],[-np.eye(n),np.zeros((n,n))]])
        self.symplectic_error=float(np.max(abs(self.S.T@self.symplectic@self.S-self.symplectic)))
    def at(self,s):
        y=self.sol.sol(s).T
        return y[:,:self.d],y[:,self.d:].reshape(len(s),self.d,self.d)
    def coefficients(self,s,sites):
        n=self.n; mu,S=self.at(s); M=-self.symplectic@np.swapaxes(S,1,2)@self.symplectic
        a=np.einsum('k,skj->sj',self.ax,M[:,:,n+np.asarray(sites)]);b=np.einsum('k,skj->sj',self.ap,M[:,:,n+np.asarray(sites)])
        cov=.5*np.einsum('sik,k->si',S[:,sites,:],self.ax)
        return mu,S,a,b,cov
    def expectation(self,sites,order=64):
        q,w=roots_legendre(order); mu,S,a,b,cov=self.coefficients(self.t*(q+1)/2,sites); u=mu[:,sites]
        e=(u+1j*cov)*np.exp(1j*self.ux-self.vx/2); out=np.zeros((len(q),7));out[:,4]=(u*6*b**3/8).sum(1);out[:,5]=(e.imag*a**3).sum(1);out[:,6]=(-e.real*a**3).sum(1)
        return (w/2)@out*self.l*self.t/4
    def evaluate(self,x,p,u,sites):
        z=np.c_[x,p]-self.mu0; xf=self.ux+z@self.ax;pf=self.up+z@self.ap
        o=np.column_stack([xf/2,pf/2,xf**2/4,pf**2/4,pf**3/8,np.cos(xf),np.sin(xf)])
        mu,S,a,b,cov=self.coefficients(self.t*u,sites);xs=mu[:,sites]+np.einsum('sik,sk->si',S[:,sites,:],z)
        r=np.zeros_like(o);r[:,4]=(xs*6*b**3/8).sum(1);r[:,5]=(xs*a**3).sum(1)*np.sin(xf);r[:,6]=-(xs*a**3).sum(1)*np.cos(xf)
        return o,r*self.l*self.t/4
