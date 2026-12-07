"""IX-QFT-09: variance/cost allocation for finite-step leading Moyal correction."""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-06'))
from response import draw, estimates, params, OBS
import numpy as np
import json,time,resource,platform
B=8; M=512; DT=.025; FIT=6; REPS=12
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.)]
POWERS=(16,32,64,128,256)
EQUAL=(64,)*8; FIXED=(128,128,64,64,32,32,32,32)
ARMS=('joint','equal','fixed','adaptive')

def stratum(case,b,m,seed):
    n,l,J,t=case; j,sites,mx,mp=params(n)
    start=time.perf_counter(); x,p,u=draw(n,m,seed); u=(u+b)/B
    _,c,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0)
    return c[:,0].mean(0),time.perf_counter()-start

def panel(case,allocation,seed):
    start=time.perf_counter(); n,l,J,t=case
    if allocation is None:
        j,sites,mx,mp=params(n); x,p,u=draw(n,M,seed)
        _,c,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0); y=c[:,0].mean(0)
    else:
        y=np.mean([stratum(case,b,m,seed+b+1)[0] for b,m in enumerate(allocation)],axis=0)
    return y,time.perf_counter()-start

def allocate(v16,v64,cost):
    # Trace variance across seven normalized observables; shrink RQMC slopes toward IID.
    floor=max(float(np.max(v64))*1e-8,1e-30)
    v16=np.maximum(v16,floor); v64=np.maximum(v64,floor)
    slope=np.clip(.5+.5*np.log(v16/v64)/np.log(4),.25,3.)
    costs=np.maximum(cost,1e-12)
    var=v64[:,None]*(64/np.array(POWERS)[None,:])**slope[:,None]
    c=costs[:,None]*np.array(POWERS)[None,:]
    var/=v64.sum(); c/=(costs*64).sum()
    # DP over powers of two and total path count, sweeping cost penalties.
    candidates={EQUAL,FIXED}
    for eta in np.r_[0.,np.geomspace(.01,100,41)]:
        dp={0:(0.,())}
        for b in range(B):
            nxt={}
            for used,(loss,a) in dp.items():
                for j,m in enumerate(POWERS):
                    if used+m>M: continue
                    val=loss+var[b,j]+eta*c[b,j]
                    if used+m not in nxt or val<nxt[used+m][0]: nxt[used+m]=(val,a+(m,))
            dp=nxt
        candidates.add(dp[M][1])
    def objective(a):
        idx=[POWERS.index(m) for m in a]
        return float(var[np.arange(B),idx].sum()*c[np.arange(B),idx].sum())
    chosen=min(candidates,key=lambda a:(objective(a),a))
    return chosen,slope,objective(chosen)

def fit(case,i):
    start=time.perf_counter(); samples=[]
    for m in (16,64):
        for r in range(FIT):
            for b in range(B):
                seed=100000+i*10000+m*100+r*B+b
                y,s=stratum(case,b,m,seed); samples.append(dict(m=m,r=r,b=b,seed=seed,y=y.tolist(),s=s))
    v={}; c={}
    for m in (16,64):
        a=np.array([r['y'] for r in samples if r['m']==m]).reshape(FIT,B,len(OBS))
        v[m]=a.var(0,ddof=1).sum(1)
        c[m]=np.median(np.array([r['s'] for r in samples if r['m']==m]).reshape(FIT,B),axis=0)/m
    a,slope,obj=allocate(v[16],v[64],c[64]); elapsed=time.perf_counter()-start
    return dict(allocation=a,slope=slope.tolist(),predicted_product=obj,training_s=elapsed,v16=v[16].tolist(),v64=v[64].tolist(),cost_per_path=c[64].tolist(),samples=samples)

def summarize(rows,training_s):
    out={}
    for arm in ARMS:
        y=np.array([r['arms'][arm]['y'] for r in rows]); times=np.array([r['arms'][arm]['s'] for r in rows]); sd=y.std(0,ddof=1)
        out[arm]=dict(mean=y.mean(0).tolist(),sd=sd.tolist(),max_sd=float(sd.max()),median_s=float(np.median(times)),sum_s=float(times.sum()))
    for arm in ARMS:
        a=out[arm]; fit_s=training_s if arm=='adaptive' else 0.
        for ref in ('joint','equal'):
            b=out[ref]; ratio=(b['max_sd']/a['max_sd'])**2
            a[ref+'_unpaid']=ratio*b['sum_s']/a['sum_s']; a[ref+'_charged']=ratio*b['sum_s']/(a['sum_s']+fit_s)
            a[ref+'_single']=ratio*b['median_s']/(a['median_s']+fit_s)
    return out

def main():
    st=time.perf_counter(); panel(CASES[0],None,99); stratum(CASES[0],0,16,98); warm=time.perf_counter()-st
    outputs=[]; fits=[]
    for i,case in enumerate(CASES):
        if i<2: fits.append(fit(case,i))
        f=fits[i%2]; a=tuple(f['allocation']); print('case',i,'allocation',a,'fit',f['training_s'],flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                seed=200000+i*100000+h*10000+r*100
                row={'seed':seed,'arms':{}}
                order=ARMS[r%4:]+ARMS[:r%4]
                for arm in order:
                    alloc={'joint':None,'equal':EQUAL,'fixed':FIXED,'adaptive':a}[arm]
                    y,s=panel(case,alloc,seed); row['arms'][arm]=dict(y=y.tolist(),s=s)
                rows.append(row)
            summary=summarize(rows,f['training_s']); cohorts.append(dict(rows=rows,summary=summary)); print(i,h,[(k,round(v['joint_charged'],3),round(v['equal_charged'],3)) for k,v in summary.items()],flush=True)
        outputs.append(dict(case=case,fit_source=i%2,cohorts=cohorts))
        (ROOT/'receipts'/'run.json').write_text(json.dumps(dict(cases=outputs,fits=fits,observables=OBS,config=dict(B=B,M=M,DT=DT,FIT=FIT,REPS=REPS,powers=POWERS,equal=EQUAL,fixed=FIXED),warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform()),separators=(',',':'))+'\n')
if __name__=='__main__':main()
