"""IX-QFT-10: frozen Gaussian radial/time stratification pilot."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-06'))
from response import draw, estimates, params, OBS
from scipy.stats import qmc, chi2
from scipy.special import ndtri
import numpy as np
import json, time, resource, platform
M=512; B=8; K=4; DT=.025; REPS=12
CUTS=np.array([0.,.5,.875,.96875,1.]); MASS=np.diff(CUTS)
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.)]
ARMS=('joint','time','radial_joint','radial','cross')
BASE='91909745e888d06157644fd32a547561ccb91ad3'

def radial_draw(n,m,seed,lo=0.,hi=1.):
    """Condition standardized squared radius of five central sites (10 df).
    Gaussian direction, truncated chi-square radius, independent exterior.
    """
    assert m>0 and m&(m-1)==0
    j,sites,mx,mp=params(n); off=np.arange(n)-j
    order=np.argsort(np.abs(off)*2+(off>0)); d=2*len(sites)
    z=qmc.Sobol(2+2*n,scramble=True,seed=seed).random_base2(m.bit_length()-1)
    g=ndtri(np.clip(z[:,2:],1e-15,1-1e-15)); v=lo+(hi-lo)*z[:,1]
    r2=chi2.ppf(np.clip(v,1e-15,1-1e-15),df=d)
    norm=np.linalg.norm(g[:,:d],axis=1); assert np.all(norm>0)
    g[:,:d]*=(np.sqrt(r2)/norm)[:,None]
    x=np.empty((m,n)); p=x.copy()
    x[:,order]=g[:,0::2]/np.sqrt(2); p[:,order]=g[:,1::2]/np.sqrt(2)
    return np.ascontiguousarray(x+mx),np.ascontiguousarray(p+mp),z[:,0].copy()

def spec(arm):
    """(time index, radial index, weight, path count), -1 = unconditioned."""
    if arm in ('joint','radial_joint'): return [(-1,-1,1.,M)]
    if arm=='time': return [(b,-1,1/B,M//B) for b in range(B)]
    if arm=='radial': return [(-1,k,float(MASS[k]),M//K) for k in range(K)]
    if arm=='cross': return [(b,k,float(MASS[k]/B),M//(B*K)) for b in range(B) for k in range(K)]
    raise ValueError(arm)

def panel(case,arm,seed):
    start=time.perf_counter(); n,l,J,t=case; j,sites,mx,mp=params(n); strata=[]
    for q,(b,k,w,m) in enumerate(spec(arm)):
        ss=seed+q
        if arm in ('joint','time'): x,p,u=draw(n,m,ss)
        elif k<0: x,p,u=radial_draw(n,m,ss)
        else: x,p,u=radial_draw(n,m,ss,CUTS[k],CUTS[k+1])
        if b>=0: u=(u+b)/B
        _,c,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0)
        v=c[:,0]; y=v.mean(0)
        strata.append(dict(b=b,k=k,w=w,m=m,seed=ss,y=y.tolist(),max_abs=float(np.abs(v).max())))
    y=sum(np.array(s['y'])*s['w'] for s in strata)
    return dict(y=y.tolist(),s=time.perf_counter()-start,strata=strata)

def summarize(rows):
    out={}
    for arm in ARMS:
        y=np.array([r['arms'][arm]['y'] for r in rows]); cost=np.array([r['arms'][arm]['s'] for r in rows]); sd=y.std(0,ddof=1)
        out[arm]=dict(mean=y.mean(0).tolist(),sd=sd.tolist(),max_sd=float(sd.max()),trace_var=float((sd**2).sum()),sum_s=float(cost.sum()),median_s=float(np.median(cost)),max_path_response=max(s['max_abs'] for r in rows for s in r['arms'][arm]['strata']))
    for a in out.values():
        for ref in ('joint','time','radial_joint'):
            b=out[ref]; a[ref+'_eff']=(b['max_sd']/a['max_sd'])**2*b['sum_s']/a['sum_s']; a[ref+'_trace_eff']=b['trace_var']/a['trace_var']*b['sum_s']/a['sum_s']
    return out

def main():
    st=time.perf_counter(); panel(CASES[0],'joint',10);panel(CASES[0],'cross',100); warm=time.perf_counter()-st
    results=[]
    for i,case in enumerate(CASES):
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                seed=1000000+i*100000+h*20000+r*1000
                row=dict(seed=seed,arms={})
                for a in ARMS[r%len(ARMS):]+ARMS[:r%len(ARMS)]:
                    row['arms'][a]=panel(case,a,seed+100*ARMS.index(a))
                rows.append(row)
            summary=summarize(rows); cohorts.append(dict(rows=rows,summary=summary))
            print(i,h,[(a,round(v['joint_eff'],3),round(v['time_eff'],3),round(v['max_sd'],5)) for a,v in summary.items()],flush=True)
        results.append(dict(case=case,cohorts=cohorts))
        (ROOT/'receipts'/'run.json').write_text(json.dumps(dict(cases=results,observables=OBS,config=dict(M=M,B=B,K=K,DT=DT,REPS=REPS,cuts=CUTS.tolist(),arms=ARMS,base=BASE),warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),numpy=np.__version__),separators=(',',':'))+'\n')
if __name__=='__main__': main()
