"""CPU-only pilot: conditional covariance mixtures of four IBP estimators."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'IX-QFT-06'))
from response import *
from itertools import combinations
R=Path(__file__).resolve().parent/'receipts'; R.mkdir(exist_ok=True)
M=512; DT=.025; BINS=8
TRAIN=list(range(7100,7106)); TEST=list(range(7200,7212)); CONFIRM=list(range(7300,7308))
CASES=[(9,.2,.4,4.),(13,.2,.4,8.)]

def fit(cs,us):
    # Fit covariance within each time bin, with fixed diagonal regularization.
    # Independent per-observable convex weights (exhaustive active-set solve).
    # Discrete control uses the original IX-QFT-06 moment/cost policy.
    W=np.zeros((BINS,4,7)); pol=np.zeros(BINS,dtype=np.int64)
    for k in range(BINS):
        a=cs[(us>=k/BINS)&(us<(k+1)/BINS)]
        pol[k]=np.argmin((a[:,:,4]**2).mean(0)*[1,1.2,1.2,1])
        for j in range(7):
            v=a[:,:,j]; C=np.cov(v,rowvar=False); scale=max(np.max(np.diag(C)),1e-30)
            C=C/scale+np.diag(np.diag(C)/scale)*.05+1e-10*np.eye(4)
            best=np.inf
            for s in range(1,5):
                for ids in combinations(range(4),s):
                    ids=list(ids); sub=C[np.ix_(ids,ids)]; w=np.linalg.solve(sub,np.ones(s)); w/=w.sum()
                    if np.min(w)<-1e-10: continue
                    val=w@sub@w
                    if val<best:
                        best=val; W[k,:,j]=0; W[k,ids,j]=w
    assert np.max(abs(W.sum(1)-1))<1e-9 and np.min(W)>=-1e-9
    return W,pol

def execute(case,seed,W=None,pol=None,dt=DT):
    n,l,J,t=case; j,sites,mx,mp=params(n); start=time.perf_counter(); x,p,u=draw(n,M,seed); draw_s=time.perf_counter()-start
    start=time.perf_counter(); b,c,_=estimates(x,p,u,t,dt,l,J,j,sites,mx,mp,-1); all_s=time.perf_counter()-start
    if W is None: return c,u,all_s+draw_s
    start=time.perf_counter(); a=(c*W[np.minimum(BINS-1,(u*BINS).astype(int))]).sum(1); mix_s=all_s+time.perf_counter()-start+draw_s
    start=time.perf_counter(); bb,rr,_=estimates(x,p,u,t,dt,l,J,j,sites,mx,mp,0); raw_s=time.perf_counter()-start+draw_s
    start=time.perf_counter(); _,dd,_=estimates(x,p,u,t,dt,l,J,j,sites,mx,mp,4,pol); disc_s=time.perf_counter()-start+draw_s
    assert np.max(abs(rr[:,0]-c[:,0]))<1e-10
    assert np.max(abs(b-bb))<1e-10
    return dict(seed=seed,raw=rr[:,0].mean(0).tolist(),discrete=dd[:,0].mean(0).tolist(),mixture=a.mean(0).tolist(),raw_s=raw_s,discrete_s=disc_s,mixture_s=mix_s,base=b.mean(0).tolist())

def summarize(rows,train_s):
    out={}
    for k in ['raw','discrete','mixture']:
        v=np.array([r[k] for r in rows]); sec=float(np.median([r[k+'_s'] for r in rows])); sd=v.std(0,ddof=1)
        out[k]=dict(mean=v.mean(0).tolist(),sd=sd.tolist(),max_sd=float(max(sd)),median_s=sec)
    baseline=out['raw']['max_sd']**2*out['raw']['median_s']
    for k,a in out.items():
        a['amortized_efficiency']=baseline/(a['max_sd']**2*a['median_s']); a['one_shot_efficiency']=baseline/(a['max_sd']**2*(a['median_s']+(0 if k=='raw' else train_s)))
        a['vs_discrete_efficiency']=out['discrete']['max_sd']**2*out['discrete']['median_s']/(a['max_sd']**2*a['median_s'])
    return out

def main(i):
    case=CASES[i]; n,l,J,t=case
    j,sites,mx,mp=params(n); x,p,u=draw(n,16,42)
    warm=time.perf_counter(); estimates(x,p,u,.25,DT,l,J,j,sites,mx,mp,-1); estimates(x,p,u,.25,DT,l,J,j,sites,mx,mp,4,np.zeros(BINS,dtype=np.int64)); warm=time.perf_counter()-warm
    start=time.perf_counter(); cc=[]; uu=[]
    for seed in TRAIN:
        c,u,_=execute(case,seed); cc.append(c); uu.append(u)
    W,pol=fit(np.concatenate(cc),np.concatenate(uu)); train_s=time.perf_counter()-start
    d=dict(n=n,l=l,J=J,t=t,m=M,dt=DT,train=TRAIN,test=TEST,confirm=CONFIRM,weights=W.tolist(),policy=pol.tolist(),training_s=train_s,warm_s=warm,observables=OBS)
    path=R/f't{int(t)}.json'
    for name,seeds,other,dt in [('test',TEST,case,DT),('confirm',CONFIRM,case,DT),('transfer',list(range(7400,7408)),(n+4,.15,.4,t),DT)]:
        rows=[execute(other,seed,W,pol,dt) for seed in seeds]; d[name+'_rows']=rows; d[name+'_summary']=summarize(rows,train_s); d[name+'_case']=list(other); path.write_text(json.dumps(d,indent=2)); print(t,name,{k:{a:v[a] for a in ['max_sd','median_s','amortized_efficiency','one_shot_efficiency','vs_discrete_efficiency']} for k,v in d[name+'_summary'].items()},flush=True)
    d['rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; d['elapsed_s']=time.perf_counter()-start; path.write_text(json.dumps(d,indent=2))
if __name__=='__main__': main(int(sys.argv[1]))
