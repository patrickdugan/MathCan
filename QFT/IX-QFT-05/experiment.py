from hartree import *
from control import harmonic
import platform
CASES=[(9,0.,.4,4.),(9,.025,.15,2.),(9,.05,.15,4.),(9,.1,.25,4.),(9,.2,.4,4.),(13,.2,.4,8.)]
TRAIN=list(range(5100,5104)); TEST=list(range(5200,5212)); M=1024; DT=.025

def coefficients(y,z):
    y=y-y.mean(0);z=z-z.mean(0);den=np.sum(z*z,axis=0)
    return np.clip(np.divide(np.sum(y*z,axis=0),den,out=np.zeros_like(den),where=den>1e-28),-3,3)

def case(n,l,J,t):
    j=n//2; sites=np.flatnonzero(abs(np.arange(n)-j)<=2)
    st=time.perf_counter(); hf,herr=harmonic(n,J,j,sites,t); ht=time.perf_counter()-st
    st=time.perf_counter(); g=Gaussian(n,l,J,j,t); ge=g.expectation(sites); ge32=g.expectation(sites,32); gt=time.perf_counter()-st
    rows=[]; train=[]
    for seed in TRAIN+TEST:
        st=time.perf_counter(); x,p,u=draw(n,M,seed); sampling=time.perf_counter()-st
        st=time.perf_counter(); b,c=run(x,p,u,t,DT,l,J,j,sites); c=c.sum(1); rt=time.perf_counter()-st
        st=time.perf_counter(); h,hr,eh,er=hf(x,p,u,l); htime=time.perf_counter()-st
        st=time.perf_counter(); a,ar=g.evaluate(x,p,u,sites); atime=time.perf_counter()-st
        y=b+c; htot=h+hr; gtot=a+ar
        row=dict(seed=seed,sample_s=sampling,raw_s=rt,harmonic_s=htime,hartree_s=atime,raw=y.mean(0).tolist(),base=b.mean(0).tolist(),corr=c.mean(0).tolist(),harmonic=(y-htot).mean(0).tolist(),hartree=(y-gtot).mean(0).tolist(),hcenter=(htot.mean(0)-eh-er).tolist(),gcenter=(gtot.mean(0)-g.eo-ge).tolist(),hcorr_center=(hr.mean(0)-er).tolist(),gcorr_center=(ar.mean(0)-ge).tolist())
        row['harmonic']=(np.array(row['harmonic'])+eh+er).tolist();row['hartree']=(np.array(row['hartree'])+g.eo+ge).tolist()
        (train if seed in TRAIN else rows).append(row)
    bh=coefficients(np.array([r['raw'] for r in train]),np.array([r['hcenter'] for r in train]));bg=coefficients(np.array([r['raw'] for r in train]),np.array([r['gcenter'] for r in train]))
    for r in rows:
        r['harmonic_fit']=(np.array(r['raw'])-bh*np.array(r['hcenter'])).tolist();r['hartree_fit']=(np.array(r['raw'])-bg*np.array(r['gcenter'])).tolist()
        r['harmonic_corr']=(np.array(r['corr'])-r['hcorr_center']).tolist();r['hartree_corr']=(np.array(r['corr'])-r['gcorr_center']).tolist()
    keys=['raw','harmonic','hartree','harmonic_fit','hartree_fit','corr','harmonic_corr','hartree_corr']
    sds={k:np.std([r[k] for r in rows],axis=0,ddof=1).tolist() for k in keys}; means={k:np.mean([r[k] for r in rows],axis=0).tolist() for k in keys}
    result=dict(n=n,l=l,J=J,t=t,m=M,dt=DT,sites=sites.tolist(),harmonic_setup_s=ht,hartree_setup_s=gt,hartree_expectation=g.eo.tolist(),hartree_correction=ge.tolist(),hartree_quadrature_gap=float(max(abs(ge-ge32))),harmonic_quadrature_gap=herr,symplectic_error=g.symplectic_error,beta_h=bh.tolist(),beta_g=bg.tolist(),train=train,test=rows,sd=sds,means=means)
    print(n,l,t,'worst SD', {k:round(max(sds[k]),7) for k in keys}, 'setup',round(gt,4),flush=True)
    return result
if __name__=='__main__':
    st=time.perf_counter();x,p,u=draw(3,16,1);run(x,p,u,1.,.05,.05,.15,1,np.arange(3));warm=time.perf_counter()-st
    rows=[]
    for n,l,J,t in CASES:
        rows.append(case(n,l,J,t));(R/'main.json').write_text(json.dumps(dict(cases=rows,train=TRAIN,test=TEST,warm_s=warm,platform=platform.platform(),rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,elapsed_s=time.perf_counter()-st,observables=OBS),indent=2))
