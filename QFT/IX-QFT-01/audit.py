"""Independent analytic Gaussian reference and high-order strong-case refinement."""
from run import *
from scipy.linalg import expm

def gaussian_reference(d,g,t):
    K=np.eye(d)
    if d==2:K[0,1]=K[1,0]=g
    A=np.block([[np.zeros((d,d)),np.eye(d)],[-K,np.zeros((d,d))]])
    S=expm(t*A); xc,pc=CENTERS[d]; mu=S@np.r_[xc,pc];cov=.5*S@S.T
    v={}
    for name,j,side,power,scale in specs(d):
        i=j+(d if side=='p' else 0);m=mu[i];s=cov[i,i];v[name]=[None,m,m*m+s,m**3+3*m*s][power]/scale
    if d==2:v['x1x2']=(mu[0]*mu[1]+cov[0,1])/4
    for name,k,l in chars(d):
        z=np.r_[k,l];v[name]=np.exp(1j*z@mu-.5*z@cov@z)
    purity=1/(2*np.sqrt(np.linalg.det(cov[np.ix_([0,d],[0,d])])))
    return v,purity

def main():
    t0=time.perf_counter();rows=[]
    for d,g in [(1,0.),(2,.65)]:
        q,_=quantum(d,0.,g,512 if d==1 else 128,.005)
        for t,(v,diag) in zip(TIMES,q):
            ref,purity=gaussian_reference(d,g,t);rows.append({'d':d,'time':t,'max_quantum_vs_exact_gaussian':max(abs(v[k]-ref[k]) for k in v),'exact_purity':float(purity),'purity_error':abs(diag.get('purity',1.)-purity)})
    q,_=quantum(1,.8,0.,768,.0025)
    c1,t1=classical(1,.8,0.,192,.0025,1701)
    c2,t2=classical(1,.8,0.,256,.0025,1702)
    # independent extra quadrature order + same fine timestep; compare actual classical refinement
    strong=[]
    for t,(v,dg),(u,dc),(w,df) in zip(TIMES,q,c1,c2):
        gap={k:abs(v[k]-w[k]) for k in v};ref={k:abs(u[k]-w[k]) for k in v};key=max(gap,key=gap.get)
        strong.append({'time':t,'max_gap':gap[key],'worst':key,'max_classical_refinement':max(ref.values()),'worst_observable_refinement':ref[key],'negative_mass':dg['negative_mass'],'q_momentum_edge_mass':dg['momentum_edge_mass'],'q_boundary_mass':dg['boundary_mass']})
    result={'analytic_gaussian':rows,'strong_refined':strong,'refined_classical_wall_s':[t1,t2],'elapsed_s':time.perf_counter()-t0,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'checks':{'gaussian_oracle':max(a['max_quantum_vs_exact_gaussian'] for a in rows)<1e-4,'purity_oracle':max(a['purity_error'] for a in rows)<1e-4}}
    (Path(__file__).parent/'receipts'/'audit.json').write_text(json.dumps(result,indent=2,default=lambda v:v.item())+'\n')
    print(json.dumps(result,indent=2,default=lambda v:v.item()))
    if not all(result['checks'].values()):raise SystemExit(1)
if __name__=='__main__':main()
