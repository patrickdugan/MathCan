"""Conditional time quadrature of the radius-two leading Moyal response."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-06'))
from response import draw, estimates, params, OBS
from gym import path, jet, njit
import numpy as np
import json, time, resource, platform, gzip, math
BASE='05a390b2afff8b5ce2dafb5637ae0ec495817eff'
DT=1/64; M=512; REPS=12; A_REPS=8; A_M=16
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.)]
KS=(2,4,8,16,32); ALL_K=KS+(64,128); ARMS=('joint',)+tuple('k'+str(k) for k in KS)

def nodes(t,K):
    steps=int(round(t/DT)); assert steps%(2*K)==0
    return (2*np.arange(K,dtype=np.int64)+1)*(steps//(2*K))

@njit(cache=True)
def evaluate(x,p,idx,t,dt,l,J,j,sites):
    """idx: (roots,nodes), aligned integer insertion points, one path per root."""
    out=np.zeros((len(x),idx.shape[1],7))
    for a in range(len(x)):
        X,pf,h=path(x[a],p[a],t,dt,l,J)
        for b in range(idx.shape[1]):
            q=idx[a,b]
            for i in sites:
                out[a,b]+=t*l/4*X[q,i]*jet(X[q:],pf,h,l,J,i,j)
    return out

def call(case,x,p,idx):
    n,l,J,t=case; j,sites,*_=params(n)
    return evaluate(x,p,np.ascontiguousarray(idx),t,DT,l,J,j,sites)

def panel(case,arm,seed):
    st=time.perf_counter(); n,l,J,t=case
    K=1 if arm=='joint' else int(arm[1:]); m=M//K
    x,p,u=draw(n,m,seed)
    if arm=='joint': idx=nodes(t,128)[np.minimum((128*u).astype(int),127)][:,None]
    else: idx=np.broadcast_to(nodes(t,K),(m,K)).copy()
    v=call(case,x,p,idx); g=v.mean(1); a=np.abs(v.reshape(-1,7)); top=np.partition(a,len(a)-math.ceil(.01*len(a)),axis=0)[-math.ceil(.01*len(a)):].sum(0)
    assert np.isfinite(v).all()
    return dict(seed=seed,roots=m,nodes=K,y=g.mean(0).tolist(),max_abs=a.max(0).tolist(),top_fraction=np.divide(top,a.sum(0),out=np.zeros(7),where=a.sum(0)>0).tolist(),s=time.perf_counter()-st)

def summary(rows):
    out={}
    for a in ARMS:
        p=[r['arms'][a] for r in rows]; v=np.array([r['y'] for r in p]); sd=v.std(0,ddof=1); s=sum(r['s'] for r in p)
        out[a]=dict(mean=v.mean(0).tolist(),sd=sd.tolist(),max_sd=float(sd.max()),trace_var=float(sd@sd),sum_s=s,median_s=float(np.median([r['s'] for r in p])))
    for a in ARMS:
        q=out['joint']; p=out[a]; p['eff']=q['max_sd']**2*q['sum_s']/(p['max_sd']**2*p['sum_s']);p['trace_eff']=q['trace_var']*q['sum_s']/(p['trace_var']*p['sum_s'])
    return out

def audit_panel(case,seed):
    n,l,J,t=case; j,sites,mx,mp=params(n); x,p,u=draw(n,A_M,seed)
    idx=np.concatenate([nodes(t,K) for K in ALL_K]); v=call(case,x,p,np.broadcast_to(idx,(A_M,len(idx))).copy());means={}; k0=0
    for K in ALL_K:
        vals=v[:,k0:k0+K];means[str(K)]=vals.mean(1);k0+=K
    rr=v[:,-128:]; g=means['128']; snapped=nodes(t,128)[np.minimum((128*u).astype(int),127)]
    grid=call(case,x,p,snapped[:,None])[:,0]; ug=snapped*DT/t
    _,aligned,_=estimates(x,p,ug,t,DT,l,J,j,sites,mx,mp,0)
    _,continuous,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0)
    _,previous,_=estimates(x,p,u,t,.025,l,J,j,sites,mx,mp,0)
    return dict(seed=seed,means={K:w.tolist() for K,w in means.items()},time_var=rr.var(1).mean(0).tolist(),aligned_max=float(np.max(np.abs(grid-aligned[:,0]))),continuous_diff=(grid-continuous[:,0]).mean(0).tolist(),prior_dt_diff=(continuous[:,0]-previous[:,0]).mean(0).tolist(),ref_root_var=g.var(0,ddof=1).tolist())

def audit_summary(panels):
    ref=np.concatenate([np.array(r['means']['128']) for r in panels]); tv=np.mean([r['time_var'] for r in panels],axis=0); bv=ref.var(0,ddof=1); out={}
    for K in ALL_K[:-1]:
        d=np.array([(np.array(r['means'][str(K)])-np.array(r['means']['128'])).mean(0) for r in panels]);mu=d.mean(0);se=d.std(0,ddof=1)/np.sqrt(len(d));out[str(K)]=dict(mean_diff=mu.tolist(),se=se.tolist(),max_mean_gap=float(np.abs(mu).max()),max_screen=float((np.abs(mu)+3*se).max()))
    for key in ('continuous_diff','prior_dt_diff'):
        d=np.array([r[key] for r in panels]);out[key]=dict(mean=d.mean(0).tolist(),se=(d.std(0,ddof=1)/np.sqrt(len(d))).tolist())
    out['variance']=dict(time=tv.tolist(),root=bv.tolist(),time_fraction=np.divide(tv,tv+bv,out=np.zeros(7),where=tv+bv>0).tolist());out['aligned_max']=max(r['aligned_max'] for r in panels)
    return out

def main():
    start=time.perf_counter();panel(CASES[0],'joint',1);audit_panel(CASES[0],2);warm=time.perf_counter()-start;results=[]
    for i,case in enumerate(CASES):
        ap=[audit_panel(case,9000000+1000*i+r) for r in range(A_REPS)]; audit=audit_summary(ap);print('audit',i,'bias screens',[(k,round(audit[k]['max_screen'],6)) for k in map(str,ALL_K[:-1])],'aligned',audit['aligned_max'],flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                shift=r%len(ARMS); row={'arms':{}}
                for a in ARMS[shift:]+ARMS[:shift]: row['arms'][a]=panel(case,a,3000000+i*100000+h*10000+r*100+ARMS.index(a))
                rows.append(row)
            sm=summary(rows);cohorts.append(dict(rows=rows,summary=sm));print('case',i,'cohort',h,[(a,round(sm[a]['eff'],3)) for a in ARMS],flush=True)
        results.append(dict(case=case,audit_panels=ap,audit=audit,cohorts=cohorts))
        record=dict(base=BASE,observables=OBS,config=dict(DT=DT,M=M,REPS=REPS,A_REPS=A_REPS,A_M=A_M,arms=ARMS,all_k=ALL_K),cases=results,warm_s=warm,elapsed_s=time.perf_counter()-start,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),numpy=np.__version__)
        with gzip.GzipFile(filename=str(ROOT/'receipts/run.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(record,separators=(',',':'),allow_nan=False)+'\n').encode())
if __name__=='__main__':main()
