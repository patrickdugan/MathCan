"""CPU Moyal hierarchy and trajectory-derivative pilot."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
import time,json,csv,resource,platform
from pathlib import Path
import numpy as np
import scipy
from scipy.fft import fft,ifft
from scipy.special import ndtri
from scipy.stats import qmc
from reference import specs,chars,quantum
OUT=Path(__file__).parent/'receipts';OUT.mkdir(exist_ok=True)
NAMES=[s[0] for s in specs(1)]+[s[0] for s in chars(1)]
TS=(.5,1.,2.,4.); DEV=(0.,.05,.2,.8); TEST=(.025,.1,.35,.6); TOLS=(.01,.03,.1)
def measure(W,x,p,dx,dp):
    b=[]
    for _,j,side,k,scale in specs(1):b.append(np.sum(W*(x if side=='x' else p)**k,axis=(-2,-1))*dx*dp/scale)
    for _,k,l in chars(1):b.append(np.sum(W*np.exp(1j*(k[0]*x+l[0]*p)),axis=(-2,-1))*dx*dp)
    return np.stack(b,axis=-1)
def spectral(lam,n,dt,depth=2,full=False,L=9.,P=12.):
    tic=time.perf_counter();dx=2*L/n;dp=2*P/n
    x=(-L+dx*np.arange(n))[:,None];p=(-P+dp*np.arange(n))[None,:]
    k=2*np.pi*np.fft.fftfreq(n,dx)[:,None];eta=2*np.pi*np.fft.fftfreq(n,dp)[None,:]
    drift=np.exp(-.5j*dt*k*p);kick=np.exp(1j*dt*(x+lam*x**3)*eta);q=1j*dt*lam*x*eta**3/4
    W=np.zeros((1 if full else depth+1,n,n));W[0]=np.exp(-(x-1.5)**2-(p-.5)**2)/np.pi
    if full:kick=kick*np.exp(q)
    coeff=[np.ones_like(q),q,q*q/2][:depth+1];result={};start=0
    for t in TS:
        for _ in range(start,round(t/dt)):
            W=ifft(fft(W,axis=-2)*drift,axis=-2).real; F=fft(W,axis=-1)
            if not full:
                for j in range(depth,0,-1):
                    for r in range(1,j+1):F[j]+=coeff[r]*F[j-r]
            F*=kick; W=ifft(F,axis=-1).real;W=ifft(fft(W,axis=-2)*drift,axis=-2).real
        start=round(t/dt)
        result[t]={'terms':measure(W,x,p,dx,dp),'mass':W.sum(axis=(-2,-1))*dx*dp,'l1':abs(W).sum(axis=(-2,-1))*dx*dp,'edge_l1':(abs(W[:,abs(x[:,0])>L-1,:]).sum(axis=(-2,-1))+abs(W[:,:,abs(p[0])>P-1]).sum(axis=(-2,-1)))*dx*dp,'elapsed_s':time.perf_counter()-tic}
    return result
# Third derivatives of discrete velocity-Verlet, initial momentum perturbation.
def advance(lam,x,p,h,n,jet=False):
    if jet:
        x1=np.zeros_like(x);x2=x1.copy();x3=x1.copy();p1=np.ones_like(p);p2=x1.copy();p3=x1.copy()
    for _ in range(n):
        for half in (0,1):
            if jet:
                a=1+3*lam*x*x;b=6*lam*x;c=6*lam
                p3-=h/2*(a*x3+3*b*x1*x2+c*x1*x1*x1);p2-=h/2*(a*x2+b*x1*x1);p1-=h/2*a*x1
            p=p-h/2*(x+lam*x*x*x)
            if half==0:
                x=x+h*p
                if jet:x1+=h*p1;x2+=h*p2;x3+=h*p3
    return (x,p,x1,p1,x2,p2,x3,p3) if jet else (x,p)
def trajectory(lam,t,power,n,seed):
    tic=time.perf_counter();u=qmc.Sobol(3,scramble=True,seed=seed).random_base2(power);z=ndtri(u[:,:2])/np.sqrt(2);s=t*u[:,2];x0,p0=z[:,0]+1.5,z[:,1]+.5
    x,p=advance(lam,x0,p0,t/n,n);base=[]
    for _,j,side,k,scale in specs(1):base.append(np.mean((x if side=='x' else p)**k)/scale)
    for _,k,l in chars(1):base.append(np.mean(np.exp(1j*(k[0]*x+l[0]*p))))
    base_s=time.perf_counter()-tic
    xs,ps=advance(lam,x0,p0,s/n,n);x,p,x1,p1,x2,p2,x3,p3=advance(lam,xs,ps,(t-s)/n,n,True);deriv=[]
    for _,j,side,k,scale in specs(1):
        a,b,c,d=(x,x1,x2,x3) if side=='x' else (p,p1,p2,p3)
        d3=d if k==1 else 2*a*d+6*b*c if k==2 else 3*a*a*d+18*a*b*c+6*b**3
        deriv.append(np.mean(xs*d3)*lam*t/(4*scale))
    for _,k,l in chars(1):
        a=k[0]*x+l[0]*p;b=k[0]*x1+l[0]*p1;c=k[0]*x2+l[0]*p2;d=k[0]*x3+l[0]*p3
        deriv.append(np.mean(xs*np.exp(1j*a)*(1j*d-3*b*c-1j*b**3))*lam*t/4)
    return np.array(base),np.array(deriv),base_s,time.perf_counter()-tic
def err(a,b):return float(np.max(abs(a-b)))
def ser(v):return [[float(z.real),float(z.imag)] for z in v]
def main():
    tic=time.perf_counter();rows=[];obs=[];traj=[];checks={};costs=[]
    for lam in DEV+TEST:
        q0,tq0=quantum(1,lam,0.,384,.005);q1,tq1=quantum(1,lam,0.,512,.0025)
        q={t:np.array([q1[i+1][0][k] for k in NAMES]) for i,t in enumerate(TS)}
        a=spectral(lam,96,.02,2);b=spectral(lam,160,.01,2);f=spectral(lam,160,.01,0,True)
        costs.append({'lambda':lam,'wave_reference_coarse_s':tq0,'wave_reference_fine_s':tq1,'hierarchy_coarse_s':a[4.]['elapsed_s'],'hierarchy_fine_s':b[4.]['elapsed_s'],'full_wigner_s':f[4.]['elapsed_s']})
        for i,t in enumerate(TS):
            A=np.cumsum(a[t]['terms'],axis=0);B=np.cumsum(b[t]['terms'],axis=0);Q=q[t]
            r={'lambda':lam,'split':'dev' if lam in DEV else 'holdout','time':t,'q_refinement':err(Q,np.array([q0[i+1][0][k] for k in NAMES])),'full_wigner_gap':err(f[t]['terms'][0],Q),'full_wigner_mass_error':float(abs(f[t]['mass'][0]-1)), 'full_wigner_edge_l1':float(f[t]['edge_l1'][0])}
            for j in range(3):
                r.update({f'error{j}':err(B[j],Q),f'refine{j}':err(B[j],A[j]),f'term{j}':float(np.max(abs(b[t]['terms'][j]))),f'l1_{j}':float(b[t]['l1'][j]),f'edge_{j}':float(b[t]['edge_l1'][j]),f'mass_error{j}':float(abs(b[t]['mass'][j]-(j==0)))})
                for k,name in enumerate(NAMES):obs.append({'lambda':lam,'time':t,'observable':name,'depth':j,'approx_re':B[j,k].real,'approx_im':B[j,k].imag,'ref_re':Q[k].real,'ref_im':Q[k].imag,'error':abs(B[j,k]-Q[k]),'refinement':abs(B[j,k]-A[j,k])})
            rows.append(r)
        for t in (1.,4.):
            c,d,cb,ct=trajectory(lam,t,11,round(t/.02),7101);e,g,eb,et=trajectory(lam,t,13,round(t/.01),7102);B=b[t]['terms'];Q=q[t]
            traj.append({'lambda':lam,'time':t,'base_gap':err(e,Q),'corrected_gap':err(e+g,Q),'base_refinement':err(c,e),'correction_refinement':err(d,g),'base_grid_gap':err(e,B[0]),'correction_grid_gap':err(g,B[1]),'fine_base_s':eb,'fine_total_s':et,'coarse_total_s':ct,'fine_samples':8192,'coarse_samples':2048,'base':ser(e),'correction':ser(g)})
        print('lambda',lam,'t4',[(round(rows[-1][f'error{j}'],5),round(rows[-1][f'refine{j}'],5)) for j in range(3)],'traj',round(traj[-1]['corrected_gap'],5),'time',round(time.perf_counter()-tic,2),flush=True)
    def choose(r,tol,k):
        for j in (0,1):
            if k*(r[f'refine{j}']+r[f'term{j+1}']+r[f'refine{j+1}'])<=tol:return j
        return 'fallback'
    controller=[]
    for tol in TOLS:
        mult=next((k for k in (1,2,4,8) if all((j:=choose(r,tol,k))=='fallback' or r[f'error{j}']<=tol for r in rows if r['split']=='dev')),16)
        for r in rows:
            j=choose(r,tol,mult);controller.append({'lambda':r['lambda'],'time':r['time'],'split':r['split'],'tol':tol,'multiplier':mult,'choice':j,'accepted_error':None if j=='fallback' else r[f'error{j}'],'false_accept':False if j=='fallback' else bool(r[f'error{j}']>tol)})
    checks['harmonic_zero_corrections']=all(r['term1']<1e-12 and r['term2']<1e-12 for r in rows if r['lambda']==0)
    checks['harmonic_base_agreement']=all(r['error0']<1e-3 for r in rows if r['lambda']==0)
    checks['harmonic_jet_zero']=all(max(abs(complex(*v)) for v in r['correction'])<1e-12 for r in traj if r['lambda']==0)
    checks['wave_refinement']=max(r['q_refinement'] for r in rows)<.002
    checks['full_wigner_mass']=max(r['full_wigner_mass_error'] for r in rows)<1e-8
    checks['full_wigner_reference']=max(r['full_wigner_gap'] for r in rows)<.005
    checks['hierarchy_mass']=max(r[f'mass_error{j}'] for r in rows for j in range(3))<1e-6
    checks['jet_grid_weak_early']=all(r['correction_grid_gap']<.01 for r in traj if r['lambda']<=.1 and r['time']==1.)
    result={'rows':rows,'trajectory':traj,'controller':controller,'checks':checks,'costs':costs,'elapsed_s':time.perf_counter()-tic,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'env':{'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'platform':platform.platform()},'configuration':{'dev':DEV,'holdout':TEST,'times':TS,'tolerances':TOLS,'grid':[96,160],'dt':[.02,.01],'phase_box':[9,12]}}
    (OUT/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    for name,data in [('observables',obs),('summary',rows),('controller',controller),('trajectory',[{k:v for k,v in r.items() if k not in ('base','correction')} for r in traj])]:
        with (OUT/(name+'.csv')).open('w') as f:w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
    print(checks,'elapsed',result['elapsed_s'],'RSS',result['peak_rss_kib'],flush=True)
if __name__=='__main__':main()
