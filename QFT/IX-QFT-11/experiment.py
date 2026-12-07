"""Frozen Gaussian coordinate transport pilot (CPU, finite-step first Moyal)."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-06'))
from response import draw, estimates, params, OBS
from scipy.stats import qmc, chi2
from scipy.special import ndtri
import numpy as np
import json, time, resource, platform, math
BASE='2da357398b7d8d5a4a7b84fc2cd084d15ed5d5c9'
M=512; REPS=20; REF_M=4096; REF_REPS=8; DT=.025
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.)]
ARMS=('joint','padded','radial1','radial3','radial5','radial_all')

def transformed(n,m,seed,arm,return_radius=False):
    if arm=='joint': return draw(n,m,seed)
    assert m>0 and m&(m-1)==0
    j,_,mx,mp=params(n); off=np.arange(n)-j
    order=np.argsort(np.abs(off)*2+(off>0))
    z=qmc.Sobol(2+2*n,scramble=True,seed=seed).random_base2(m.bit_length()-1)
    g=ndtri(np.clip(z[:,2:],1e-15,1-1e-15))
    d=0 if arm=='padded' else 2*(n if arm=='radial_all' else int(arm[6:]))
    if d:
        r2=chi2.ppf(np.clip(z[:,1],1e-15,1-1e-15),df=d)
        norm=np.linalg.norm(g[:,:d],axis=1)
        assert np.all(norm>0)
        g[:,:d]*=(np.sqrt(r2)/norm)[:,None]
    x=np.empty((m,n)); p=x.copy()
    x[:,order]=g[:,0::2]/np.sqrt(2); p[:,order]=g[:,1::2]/np.sqrt(2)
    sample=(np.ascontiguousarray(x+mx),np.ascontiguousarray(p+mp),z[:,0].copy())
    return (*sample,z[:,1].copy(),d) if return_radius else sample

def panel(case,arm,seed,m):
    st=time.perf_counter(); n,l,J,t=case; j,sites,mx,mp=params(n)
    x,p,u=transformed(n,m,seed,arm)
    _,c,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0)
    v=c[:,0]; y=v.mean(0); a=np.abs(v); k=math.ceil(.01*m)
    top=np.partition(a,m-k,axis=0)[-k:].sum(0)
    frac=np.divide(top,a.sum(0),out=np.zeros(7),where=a.sum(0)>0)
    assert np.isfinite(v).all()
    return dict(seed=seed,m=m,y=y.tolist(),max_abs=a.max(0).tolist(),top_fraction=frac.tolist(),s=time.perf_counter()-st)

def summary(rows,ref):
    rv=np.array([p['y'] for p in ref]); rm=rv.mean(0); rse=rv.std(0,ddof=1)/np.sqrt(len(rv)); out={}
    for a in ARMS:
        p=[r['arms'][a] for r in rows]; v=np.array([x['y'] for x in p]); s=v.std(0,ddof=1); mu=v.mean(0)
        diff=mu-rm; se=np.sqrt(s*s/len(p)+rse*rse)
        out[a]=dict(mean=mu.tolist(),sd=s.tolist(),max_sd=float(s.max()),trace_var=float(s@s),sum_s=sum(x['s'] for x in p),median_s=float(np.median([x['s'] for x in p])),max_abs=max(max(x['max_abs']) for x in p),max_top_fraction=max(max(x['top_fraction']) for x in p),max_ref_gap=float(np.abs(diff).max()),max_standardized_gap=float(np.max(np.divide(np.abs(diff),se,out=np.zeros(7),where=se>0))))
    for a in ARMS:
        for b in ('joint','padded'):
            p=out[a]; q=out[b]
            p[b+'_eff']=q['max_sd']**2*q['sum_s']/(p['max_sd']**2*p['sum_s'])
            p[b+'_trace_eff']=q['trace_var']*q['sum_s']/(p['trace_var']*p['sum_s'])
            p[b+'_ref_gap_eff']=q['max_ref_gap']**2*q['sum_s']/(p['max_ref_gap']**2*p['sum_s'])
    return out

def main():
    start=time.perf_counter(); panel(CASES[0],'joint',1,16); panel(CASES[0],'radial5',2,16); warm=time.perf_counter()-start
    results=[]
    for i,case in enumerate(CASES):
        ref=[panel(case,'joint',9000000+1000*i+r,REF_M) for r in range(REF_REPS)]
        rv=np.array([p['y'] for p in ref]); print('reference',i,'max SE',float((rv.std(0,ddof=1)/np.sqrt(REF_REPS)).max()),flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                row=dict(arms={}); shift=r%len(ARMS)
                for a in ARMS[shift:]+ARMS[:shift]:
                    seed=2000000+i*100000+h*10000+r*100+ARMS.index(a)
                    row['arms'][a]=panel(case,a,seed,M)
                rows.append(row)
            sm=summary(rows,ref); cohorts.append(dict(rows=rows,summary=sm))
            print('case',i,'cohort',h,[(a,round(sm[a]['joint_eff'],3),round(sm[a]['padded_eff'],3)) for a in ARMS],flush=True)
        results.append(dict(case=case,reference=ref,cohorts=cohorts))
        (ROOT/'receipts'/'run.json').write_text(json.dumps(dict(base=BASE,observables=OBS,config=dict(M=M,REPS=REPS,REF_M=REF_M,REF_REPS=REF_REPS,DT=DT,arms=ARMS),cases=results,warm_s=warm,elapsed_s=time.perf_counter()-start,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),numpy=np.__version__),separators=(',',':'))+'\n')
if __name__=='__main__': main()
