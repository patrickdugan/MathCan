"""Finite local Fock-space MPS, second-order onsite/coupling split.
All adjacent x*x terms commute in the projected space. SVD truncation
uses canonical Schmidt decomposition; error diagnostics are empirical.
"""
from gym import *
from scipy.linalg import expm, svd, eigh
from scipy.special import gammaln

def matrices(d,l,J,dt):
    k=d+16; a=np.diag(np.sqrt(np.arange(1,k)),1);x=(a+a.T)/np.sqrt(2);p=1j*(a.T-a)/np.sqrt(2);x2=x@x;cut=lambda A:A[:d,:d]
    H=np.diag(np.arange(d)+.5)+l/4*cut(x2@x2); U=expm(-.5j*dt*H); eig,V=eigh(cut(x));phase=np.exp(-1j*dt*J*np.outer(eig,eig));ex=expm(1j*x)
    O=[cut(x)/2,cut(p)/2,cut(x2)/4,cut(p@p)/4,cut(p@p@p)/8,cut(ex.real),cut(ex.imag)]
    return U,V,phase,O

def mps(n,d,l,J,t,dt,chi,cutoff=1e-12):
    st=time.perf_counter(); steps=round(t/dt);dt=t/steps;U,V,phase,O=matrices(d,l,J,dt);j=n//2;off=np.arange(n)-j;al=(.2+1.3*np.exp(-off**2/2)+1j*(.1+.4*np.exp(-off**2/2)))/np.sqrt(2)
    A=[]
    for alpha in al:
        k=np.arange(d);z=np.exp(-abs(alpha)**2/2)*alpha**k*np.exp(-.5*gammaln(k+1));A.append((z/np.linalg.norm(z)).reshape(1,d,1))
    loss=0.;rootloss=0.; maxbond=1; maxdiscard=0.;maxnormdrift=0.; snapshots=[]
    def apply1(Q,B):return np.einsum('ij,ajb->aib',Q,B,optimize=True)
    def canonical_gate(i,left):
        nonlocal loss,rootloss,maxbond,maxdiscard,maxnormdrift
        # rotate to x eigenbasis; act with diagonal phase; rotate back
        B=apply1(V.T,A[i]);C=apply1(V.T,A[i+1]);z=np.einsum('aib,bjc->aijc',B,C,optimize=True);z*=phase[None,:,:,None];z=np.einsum('ki,lj,aijc->aklc',V,V,z,optimize=True);a,_,_,b=z.shape
        u,s,v=svd(z.reshape(a*d,d*b),full_matrices=False,lapack_driver='gesvd',check_finite=False)
        ss=s*s; norm2=float(ss.sum());maxnormdrift=max(maxnormdrift,abs(norm2-1));# choose smallest rank with discarded mass <= cutoff, cap chi
        tail=np.r_[np.cumsum(ss[::-1])[::-1],0.]; k=min(chi,max(1,int(np.argmax(tail<=cutoff))))
        dw=float(tail[k]/norm2);loss+=dw;rootloss+=(2-2*np.sqrt(max(0.,1-dw)))**.5;maxdiscard=max(maxdiscard,dw);maxbond=max(maxbond,k)
        s=s[:k]/np.linalg.norm(s[:k]);u=u[:,:k];v=v[:k]
        if left:A[i]=u.reshape(a,d,k);A[i+1]=(s[:,None]*v).reshape(k,d,b)
        else:A[i]=(u*s[None,:]).reshape(a,d,k);A[i+1]=v.reshape(k,d,b)
    for step in range(steps):
        for i in range(n):A[i]=apply1(U,A[i])
        # start center at left for even steps and right for odd steps.
        left=step%2==0
        for i in (range(n-1) if left else range(n-2,-1,-1)):canonical_gate(i,left)
        for i in range(n):A[i]=apply1(U,A[i])
    L=np.ones((1,1),complex);Rr=np.ones((1,1),complex)
    for B in A[:j]:L=np.einsum('ab,aic,bid->cd',L,B,B.conj(),optimize=True)
    for B in A[j+1:][::-1]:Rr=np.einsum('cd,aic,bid->ab',Rr,B,B.conj(),optimize=True)
    B=A[j];rho=np.einsum('ab,aic,bjd,cd->ij',L,B,B.conj(),Rr,optimize=True); norm=float(np.trace(rho).real); rho/=norm
    return dict(n=n,d=d,l=l,J=J,t=t,dt=dt,chi=chi,values=[float(np.trace(o@rho).real) for o in O],norm=norm,maxbond=maxbond,discard_sum=loss,discard_vector_bound=rootloss,maxdiscard=maxdiscard,maxnormdrift=maxnormdrift,top2=float(np.trace(rho[-2:,-2:]).real),seconds=time.perf_counter()-st)

def main():
    rows=[]
    cases=[(2,.05,.15,2.),(4,.05,.15,4.),(8,.05,.15,4.),(8,.2,.4,2.),(16,.05,.15,2.)]
    for n,l,J,t in cases:
      for d,dt,chi in [(8,.1,12),(12,.05,20),(16,.025,24)]:
        q=mps(n,d,l,J,t,dt,chi);rows.append(q);(R/'tebd.json').write_text(json.dumps(rows,indent=2));print(n,l,J,t,d,dt,chi,'seconds',round(q['seconds'],3),'maxbond',q['maxbond'],'loss',q['discard_sum'],'normdrift',q['maxnormdrift'],flush=True)
        if n==8 and l==.2 and d==12:break
    print('RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if __name__=='__main__':main()
