"""IX-QFT-18: finite-grid end-to-end error at measured CPU budgets."""
from pathlib import Path
import os, sys, time, hashlib, gzip, json, platform, resource, importlib.util, math
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('forced17',ROOT.parent/'IX-QFT-17/run.py')
f17=importlib.util.module_from_spec(spec);spec.loader.exec_module(f17)
from gym import njit,path,jet,draw
import numpy as np
BASE='a0d3b860cef6a5884e2521eafde049bbe4879091'
PINS={'IX-QFT-17/run.py':'328b39d8afe59969d6c1ca3724e94f79fb29223a','IX-QFT-15/backward.py':'d96307dc20a959c074311974107b1b92d5b24a4f','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06','IX-QFT-16/run.py':'fe89706003593309d2f461f7d911ab4acc7a7fc5'}
DT=1/64;K=128;REPS=12;REF_REPS=8;REF_M=32;BUDGET=.075
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.),(65,.15,.4,8.)]
ARMS=('joint','mirror','force7','force9'); BASELINES=ARMS[:2]; CANDIDATES=ARMS[2:]
CAL_M={'joint':64,'mirror':64,'force7':8,'force9':8}

def check_pins():
    for p,h in PINS.items(): assert f17.git_hash((ROOT.parent/p).read_bytes())==h,p

@njit(cache=True)
def sparse(x,p,idx,t,dt,l,J,j,sites):
    """Root-specific uniform or mirror-paired insertion nodes, full path."""
    out=np.zeros((len(x),idx.shape[1],7))
    for a in range(len(x)):
        X,pf,h=path(x[a],p[a],t,dt,l,J)
        for b in range(idx.shape[1]):
            q=idx[a,b]
            for i in sites: out[a,b]+=t*l/4*X[q,i]*jet(X[q:],pf,h,l,J,i,j)
    return out

def eval_arm(case,arm,x,p,u):
    n,l,J,t=case;ns=f17.nodes(t);j=n//2;sites=np.arange(j-2,j+3,dtype=np.int64)
    if arm in BASELINES:
        a=np.minimum((K*u).astype(np.int64),K-1)
        ids=ns[a][:,None] if arm=='joint' else np.column_stack((ns[a],ns[K-1-a]))
        return sparse(x,p,ids,t,DT,l,J,j,sites)
    prepared=f17.prepare(x,p,t,DT,l,J)
    return f17.forced(case,prepared,3 if arm=='force7' else 4,ns,True)[0]

def panel(case,arm,m,seed):
    st=time.perf_counter();x,p,u=draw(case[0],m,seed);v=eval_arm(case,arm,x,p,u);g=v.mean(1);y=g.mean(0);elapsed=time.perf_counter()-st
    assert np.isfinite(v).all() and elapsed>0
    return dict(seed=seed,m=m,nodes=v.shape[1],s=elapsed,y=y.tolist(),max_abs_root=abs(g).max(0).tolist())

def calibrate(case,i):
    """Timing only; no outcome-based tuning. Nearest power of two to target."""
    rows={a:[] for a in ARMS}
    for r in range(3):
        for a in ARMS[r:]+ARMS[:r]:
            s=panel(case,a,CAL_M[a],1800000+i*10000+r*100+ARMS.index(a));rows[a].append({k:s[k] for k in ('seed','m','s','nodes')})
    counts={}
    for a in ARMS:
        per=np.median([r['s']/r['m'] for r in rows[a]])
        counts[a]=int(2**np.clip(round(math.log2(BUDGET/per)),3,11))
    return dict(rows=rows,counts=counts)

def ref_panel(case,seed):
    """Independent full-chain all-node reference plus matched spatial differences."""
    n,l,J,t=case;st=time.perf_counter();x,p,_=draw(n,REF_M,seed);ns=f17.nodes(t);j=n//2;sites=np.arange(j-2,j+3,dtype=np.int64)
    full=f17.forward(x,p,t,DT,l,J,j,sites,ns).mean(1);ref_s=time.perf_counter()-st
    st=time.perf_counter();prep=f17.prepare(x,p,t,DT,l,J);diff={}
    for a,r in [('force7',3),('force9',4)]:
        local=f17.forced(case,prep,r,ns,True)[0].mean(1);diff[a]=(local-full).tolist()
    assert np.isfinite(full).all() and all(np.isfinite(v).all() for v in diff.values())
    return dict(seed=seed,m=REF_M,full=full.tolist(),diff=diff,ref_s=ref_s,bias_audit_s=time.perf_counter()-st)

def ref_summary(rows):
    f=np.array([np.mean(r['full'],axis=0) for r in rows]); mu=f.mean(0); se=f.std(0,ddof=1)/np.sqrt(len(f)); out=dict(mean=mu.tolist(),se=se.tolist(),root_var=np.concatenate([np.array(r['full']) for r in rows]).var(0,ddof=1).tolist(),bias={})
    for a in CANDIDATES:
        d=np.array([np.mean(r['diff'][a],axis=0) for r in rows]); b=d.mean(0); bse=d.std(0,ddof=1)/np.sqrt(len(d)); screen=abs(b)+3*bse
        out['bias'][a]=dict(mean=b.tolist(),se=bse.tolist(),screen=screen.tolist(),max_screen=float(screen.max()),root_max=float(max(abs(np.array(r['diff'][a])).max() for r in rows)))
    return out

def summarize(rows,cal,ref):
    mu=np.array(ref['mean']);out={}
    for a in ARMS:
        p=[r['arms'][a] for r in rows]; y=np.array([r['y'] for r in p]);var=y.var(0,ddof=1);bias=np.array(ref['bias'][a]['mean']) if a in CANDIDATES else np.zeros(7);screen=np.array(ref['bias'][a]['screen']) if a in CANDIDATES else np.zeros(7)
        ms=var+bias*bias;conservative=var+screen*screen;direct=((y-mu)**2).mean(0)
        ss=sum(r['s'] for r in p);cs=sum(r['s'] for r in cal['rows'][a]);out[a]=dict(mean=y.mean(0).tolist(),variance=var.tolist(),mse_proxy=ms.tolist(),mse_screen=conservative.tolist(),ref_mse=direct.tolist(),max_mse=float(ms.max()),max_mse_screen=float(conservative.max()),max_ref_mse=float(direct.max()),sum_s=ss,cal_s=cs,median_s=float(np.median([r['s'] for r in p])))
    for a in CANDIDATES:
        c=out[a]; c['versus']={}
        for b in BASELINES:
            v=out[b];cost=(v['sum_s']+v['cal_s'])/(c['sum_s']+c['cal_s']); c['versus'][b]=dict(cost_ratio=cost,proxy_eff=float(v['max_mse']/c['max_mse']*cost),screen_eff=float(v['max_mse_screen']/c['max_mse_screen']*cost),ref_eff=float(v['max_ref_mse']/c['max_ref_mse']*cost),unadjusted_ref_ratio=float(v['max_ref_mse']/c['max_ref_mse']),inference_proxy_eff=float(v['max_mse']/c['max_mse']*v['sum_s']/c['sum_s']))
    return out

def gate(cases):
    result={}
    for a in CANDIDATES:
        primary=[h['summary'][a]['versus'][b] for c in cases[:4] for h in c['cohorts'] for b in BASELINES];scale=[h['summary'][a]['versus'][b] for c in cases[4:] for h in c['cohorts'] for b in BASELINES]
        match=all(2/3<=r['cost_ratio']<=1.5 for r in primary+scale);bias=max(c['reference']['summary']['bias'][a]['max_screen'] for c in cases);rmax=max(c['reference']['summary']['bias'][a]['root_max'] for c in cases)
        pri=min(min(r['proxy_eff'],r['screen_eff'],r['ref_eff']) for r in primary);sc=min(min(r['proxy_eff'],r['screen_eff'],r['ref_eff']) for r in scale) if scale else None
        result[a]=dict(min_primary=pri,min_scaling=sc,matched=match,max_bias_screen=bias,max_root_error=rmax,advance=bool(pri>=2 and sc is not None and sc>=1 and match and bias<=.005 and rmax<=.005))
    return result

def save(record):
    tmp=ROOT/'receipts/run.tmp.gz'
    with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(record,allow_nan=False,separators=(',',':'))+'\n').encode())
    tmp.replace(ROOT/'receipts/run.json.gz')

def main():
    st=time.perf_counter();check_pins();
    for a in ARMS:panel(CASES[0],a,8,1799990+ARMS.index(a))
    ref_panel(CASES[0],1799995);warm=time.perf_counter()-st;print('warmup',warm,flush=True)
    results=[]
    for i,c in enumerate(CASES):
        cal=calibrate(c,i);print('case',i,'counts',cal['counts'],flush=True)
        rr=[ref_panel(c,18100000+i*10000+r) for r in range(REF_REPS)];ref=ref_summary(rr)
        print('ref',i,'max SE',max(ref['se']),'bias',[(a,ref['bias'][a]['max_screen'],ref['bias'][a]['root_max']) for a in CANDIDATES],flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                order=ARMS[(r+h)%4:]+ARMS[:(r+h)%4];seed=18200000+i*10000+h*1000+r;arms={}
                for a in order:arms[a]=panel(c,a,cal['counts'][a],seed)
                rows.append(dict(seed=seed,order=list(order),arms=arms))
            sm=summarize(rows,cal,ref);cohorts.append(dict(rows=rows,summary=sm)); print('cohort',i,h,[(a,[(b,round(v['screen_eff'],3),round(v['ref_eff'],3),round(v['cost_ratio'],3)) for b,v in sm[a]['versus'].items()]) for a in CANDIDATES],flush=True)
        results.append(dict(case=c,calibration=cal,reference=dict(rows=rr,summary=ref),cohorts=cohorts))
        record=dict(base=BASE,pins=PINS,obs=f17.OBS,config=dict(dt=DT,k=K,reps=REPS,ref_reps=REF_REPS,ref_m=REF_M,budget=BUDGET,arms=ARMS,cal_m=CAL_M),cases=results,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),python=sys.version,numpy=np.__version__)
        if len(results)==len(CASES):record['gate']=gate(results)
        save(record)
    print('gate',record['gate'],'elapsed',record['elapsed_s'],flush=True)
if __name__=='__main__':main()
