"""CPU pilot; dimensionless m=omega=hbar=1; no fitting."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
import csv, json, time, resource, platform
from pathlib import Path
import numpy as np
import scipy
from scipy.special import roots_hermite, ndtri
from scipy.stats import qmc
from scipy.fft import fftn, ifftn
TIMES=(0.,.5,1.,2.,4.)
CASES=[('harmonic',1,0.,0.),('weak',1,.05,0.),('medium',1,.2,0.),('strong',1,.8,0.),('gaussian_pair',2,0.,.65),('nonlinear_pair',2,.2,.65)]
CENTERS={1:([1.5],[.5]),2:([1.,-.5],[.3,0.])}
def potential(x,lam,g):
    v=sum(a*a/2 for a in x)
    if len(x)==1: return v+lam*x[0]**4/4
    a,b=x; return v+g*a*b+lam*a*a*b*b/2
def grad(x,lam,g):
    if len(x)==1: return [x[0]+lam*x[0]**3]
    a,b=x; return [a+g*b+lam*a*b*b,b+g*a+lam*b*a*a]
def specs(d):
    return [(f'{side}{j+1}^{power}',j,side,power,2**power) for j in range(d) for side,power in [('x',1),('p',1),('x',2),('p',2),('p',3)]]
def chars(d):
    if d==1: return [('chi_x',[1],[0]),('chi_p',[0],[1]),('chi_xp',[1],[1]),('chi_fine',[2],[2])]
    return [('chi_x1',[1,0],[0,0]),('chi_p1',[0,0],[1,0]),('chi_joint',[1,-1],[1,1]),('chi_fine',[2,-2],[2,2])]
def quantum_obs(psi,x,p,d):
    prob=abs(psi)**2; f=fftn(psi,norm='ortho'); pp=abs(f)**2
    v={name:complex(np.sum((prob if side=='x' else pp)*(x[j] if side=='x' else p[j])**power)/scale) for name,j,side,power,scale in specs(d)}
    if d==2: v['x1x2']=complex(np.sum(prob*x[0]*x[1])/4)
    for name,k,l in chars(d):
        shifted=ifftn(f*np.exp(1j*sum(l[j]*p[j] for j in range(d))),norm='ortho')
        phase=np.exp(1j*sum(k[j]*(x[j]+l[j]/2) for j in range(d)))
        v[name]=complex(np.vdot(psi,phase*shifted))
    return v
def wigner(psi,dx):
    n=len(psi); i=np.arange(n)[:,None]; j=np.arange(-n//2,n//2)[None,:]
    a=i-j;b=i+j;valid=(a>=0)&(a<n)&(b>=0)&(b<n)
    corr=np.where(valid,np.conj(psi[np.clip(a,0,n-1)])*psi[np.clip(b,0,n-1)],0)
    w=np.fft.fftshift(np.fft.fft(np.fft.ifftshift(corr,axes=1),axis=1),axes=1).real/np.pi
    dp=np.pi/(n*dx); norm=w.sum()*dx*dp
    return {'negative_mass':float((abs(w).sum()*dx*dp-norm)/2),'wigner_norm_error':float(abs(norm-1)), 'marginal_error':float(np.max(abs(w.sum(axis=1)*dp-abs(psi)**2/dx)))}
def quantum(d,lam,g,n,dt):
    tic=time.perf_counter(); L=9.; dx=2*L/n; grid=np.linspace(-L,L,n,endpoint=False); pg=2*np.pi*np.fft.fftfreq(n,dx)
    x=np.meshgrid(*([grid]*d),indexing='ij',sparse=True); p=np.meshgrid(*([pg]*d),indexing='ij',sparse=True)
    xc,pc=CENTERS[d]; psi=np.exp(sum(-.5*(x[j]-xc[j])**2+1j*pc[j]*x[j] for j in range(d)));psi/=np.linalg.norm(psi.ravel())
    V=potential(x,lam,g);K=sum(a*a/2 for a in p);ev=np.exp(-.5j*dt*V);ek=np.exp(-1j*dt*K)
    rows=[];start=0;e0=None
    for t in TIMES:
        for _ in range(start,round(t/dt)): psi=ev*ifftn(ek*fftn(ev*psi,norm='ortho'),norm='ortho')
        start=round(t/dt);prob=abs(psi)**2;pf=abs(fftn(psi,norm='ortho'))**2
        energy=float(np.sum(V*prob)+np.sum(K*pf));e0=energy if e0 is None else e0
        diag={'norm_error':float(abs(prob.sum()-1)),'energy_drift':abs(energy-e0),'boundary_mass':float(sum(np.sum(np.where(abs(a)>L-1,prob,0)) for a in x)), 'momentum_edge_mass':float(sum(np.sum(np.where(abs(a)>.8*np.pi/dx,pf,0)) for a in p))}
        if d==1: diag.update(wigner(psi,dx))
        else:
            rho=psi@psi.conj().T;diag['purity']=float(np.sum(abs(rho)**2));diag['renyi2']=float(-np.log(diag['purity']))
        rows.append((quantum_obs(psi,x,p,d),diag))
    return rows,time.perf_counter()-tic
def init_classical(d,order,seed):
    xc,pc=CENTERS[d]
    if d==1:
        h,w=roots_hermite(order);a,b=np.meshgrid(h,h,indexing='ij');return [a.ravel()+xc[0]],[b.ravel()+pc[0]],np.outer(w,w).ravel()/np.pi
    u=qmc.Sobol(2*d,scramble=True,seed=seed).random_base2(order); z=ndtri(u)/np.sqrt(2)
    return [z[:,j]+xc[j] for j in range(d)],[z[:,j+d]+pc[j] for j in range(d)],np.full(len(z),1/len(z))
def classical(d,lam,g,order,dt,seed):
    tic=time.perf_counter();x,p,w=init_classical(d,order,seed);rows=[];start=0;e0=None;force=grad(x,lam,g)
    for t in TIMES:
        for _ in range(start,round(t/dt)):
            p=[b-.5*dt*a for a,b in zip(force,p)];x=[a+dt*b for a,b in zip(x,p)];force=grad(x,lam,g);p=[b-.5*dt*a for a,b in zip(force,p)]
        start=round(t/dt)
        v={name:complex(np.sum(w*(x[j] if side=='x' else p[j])**power)/scale) for name,j,side,power,scale in specs(d)}
        if d==2:v['x1x2']=complex(np.sum(w*x[0]*x[1])/4)
        for name,k,l in chars(d):v[name]=complex(np.sum(w*np.exp(1j*sum(k[j]*x[j]+l[j]*p[j] for j in range(d)))))
        energy=float(np.sum(w*(potential(x,lam,g)+sum(a*a/2 for a in p))));e0=energy if e0 is None else e0
        rows.append((v,{'energy_drift':abs(energy-e0)}))
    return rows,time.perf_counter()-tic
def kick_test():
    n=512;dx=18/n;x=-9+dx*np.arange(n);p=2*np.pi*np.fft.fftfreq(n,dx);lam=.2;eps=1e-4
    psi=np.exp(-.5*(x-1.5)**2+.5j*x);psi/=np.linalg.norm(psi)
    xc,pc,w=init_classical(1,96,0);v=potential([x],lam,0);f=grad(xc,lam,0)[0]
    def q(t):return np.sum(abs(fftn(psi*np.exp(-1j*t*v),norm='ortho'))**2*p**3)
    def c(t):return np.sum(w*(pc[0]-t*f)**3)
    observed=((q(eps)-q(-eps))-(c(eps)-c(-eps)))/(2*eps);target=1.5*lam*1.5
    return {'observed':float(observed),'analytic':target,'abs_error':float(abs(observed-target))}
def main():
    out=Path(__file__).parent/'receipts';out.mkdir(exist_ok=True);t0=time.perf_counter();records=[];details=[];costs={}
    for name,d,lam,g in CASES:
        q0,tq0=quantum(d,lam,g,384 if d==1 else 96,.01);q1,tq1=quantum(d,lam,g,512 if d==1 else 128,.005)
        c0,tc0=classical(d,lam,g,64 if d==1 else 15,.01,1701);c1,tc1=classical(d,lam,g,96 if d==1 else 16,.005,1702)
        costs[name]={'quantum_coarse_s':tq0,'quantum_fine_s':tq1,'classical_coarse_s':tc0,'classical_fine_s':tc1}
        for i,t in enumerate(TIMES):
            a,diag=q1[i];b,cdiag=c1[i];qo=q0[i][0];co=c0[i][0]
            gap={k:abs(a[k]-b[k]) for k in a};qe={k:abs(a[k]-qo[k]) for k in a};ce={k:abs(b[k]-co[k]) for k in a};key=max(gap,key=gap.get)
            row={'case':name,'time':t,'lambda':lam,'g':g,'max_gap':gap[key],'worst':key,'max_moment_gap':max(v for k,v in gap.items() if not k.startswith('chi')),'max_chi_gap':max(v for k,v in gap.items() if k.startswith('chi')),'q_refinement':max(qe.values()),'c_refinement':max(ce.values()),'excess_over_refinement':max(gap[k]-qe[k]-ce[k] for k in a),**diag,'classical_energy_drift':cdiag['energy_drift']}
            for k in ['negative_mass','renyi2']:
                if k in diag:row[k+'_refinement']=abs(diag[k]-q0[i][1][k])
            records.append(row)
            for k in a:details.append({'case':name,'time':t,'observable':k,'quantum_re':a[k].real,'quantum_im':a[k].imag,'classical_re':b[k].real,'classical_im':b[k].imag,'gap':gap[k],'q_refinement':qe[k],'c_refinement':ce[k]})
        print(name,'t=4', {k:records[-1][k] for k in ('max_gap','q_refinement','c_refinement')},flush=True)
    kick=kick_test();quad=[r for r in records if r['lambda']==0]
    checks={'kick':kick['abs_error']<1e-6,'quadratic':max(r['max_gap'] for r in quad)<.01,'norm':max(r['norm_error'] for r in records)<1e-9,'boundary':max(r['boundary_mass'] for r in records)<1e-8,'momentum_edge':max(r['momentum_edge_mass'] for r in records)<1e-8,'wigner_marginal':max(r.get('marginal_error',0) for r in records)<1e-9,'initial_negativity':max(r.get('negative_mass',0) for r in records if r['time']==0)<1e-9}
    for filename,rows in [('summary.csv',records),('observables.csv',details)]:
        with (out/filename).open('w') as f:
            writer=csv.DictWriter(f,fieldnames=list(dict.fromkeys(k for r in rows for k in r)));writer.writeheader();writer.writerows(rows)
    receipt={'cases':records,'kick_test':kick,'checks':checks,'costs':costs,'elapsed_s':time.perf_counter()-t0,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'platform':platform.platform(),'threads':{k:os.environ.get(k) for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS')}}
    (out/'results.json').write_text(json.dumps(receipt,indent=2)+'\n');print('checks',checks,'elapsed',receipt['elapsed_s'],'RSS',receipt['peak_rss_kib'],flush=True)
    if not all(checks.values()):raise SystemExit(1)
if __name__=='__main__':main()
