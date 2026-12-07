"""Windowed backward transport: paired full-integral CPU pilot."""
from pathlib import Path
import sys,os,time,json,hashlib,platform,resource
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-15'))
from backward import backward, forward
from gym import draw
from response import params, OBS
import numpy as np
BASE='a4ee79c7d8d5c9b1d415633a9ff14c4a9b2bd4fc'
PINS={'IX-QFT-15/backward.py':'d96307dc20a959c074311974107b1b92d5b24a4f','IX-QFT-12/experiment.py':'8150290b36908cf7915da88e8100742ce348b26d','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06'}
DT=1/64; K=128; M=4; REPS=4; RADII=(2,3,4,6); TOL=.005
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.),(33,.15,.4,4.),(65,.15,.4,8.)]
ARMS=('full',)+tuple(f'{k}{r}' for r in RADII for k in ('b','f'))+('adapt',)
def git_hash(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def check_pins():
    for f,h in PINS.items(): assert git_hash((ROOT.parent/f).read_bytes())==h, f

def nodes(t):
    s=round(t/DT); assert s%(2*K)==0
    return np.arange(1,2*K,2,dtype=np.int64)*(s//(2*K))

def window(case,x,p,r,fn,idx):
    n,l,J,t=case; j=n//2
    lo,hi=(0,n) if r is None else (max(0,j-r),min(n,j+r+1))
    sites=np.arange(j-2,j+3,dtype=np.int64)-lo
    assert sites[0]>=0 and sites[-1]<hi-lo
    v=fn(np.ascontiguousarray(x[:,lo:hi]),np.ascontiguousarray(p[:,lo:hi]),t,DT,l,J,j-lo,sites,idx)
    return v,hi-lo

def adaptive(case,x,p,idx):
    n=case[0]; prev=None; used=[]; screens=[]
    for r in RADII:
        full=2*r+1>=n
        v,w=window(case,x,p,r,forward if full else backward,idx)
        used.append(w)
        if full: return v,dict(w=w,used=used,screens=screens,reason='exact')
        a=v.mean(1)
        if prev is not None:
            gap=float(np.max(np.abs(a-prev)));screens.append(gap)
            if gap<=TOL/2: return v,dict(w=w,used=used,screens=screens,reason='screen')
        prev=a
    v,w=window(case,x,p,None,forward,idx);used.append(w)
    return v,dict(w=w,used=used,screens=screens,reason='fallback')

def timed(case,seed,arm,m=M):
    st=time.perf_counter(); x,p,_=draw(case[0],m,seed); idx=nodes(case[3])
    if arm=='adapt': v,info=adaptive(case,x,p,idx)
    else:
        r=None if arm in ('full','exactb') else int(arm[1:]);v,w=window(case,x,p,r,backward if arm.startswith('b') or arm=='exactb' else forward,idx);info=dict(w=w)
    means=v.mean(1); elapsed=time.perf_counter()-st
    assert np.isfinite(v).all()
    return v,dict(s=elapsed,means=means.tolist(),max_abs=np.max(abs(v),axis=(0,1)).tolist(),**info)

def err(a,b):
    d=abs(a-b); roots=a.mean(1)-b.mean(1)
    return dict(point_max=float(d.max()),point_scaled=float((d/np.maximum(1,abs(a))).max()),root_max=float(abs(roots).max()),panel_max=float(abs(roots.mean(0)).max()),root_by_obs=abs(roots).max(0).tolist())

def panel(case,seed,rotation):
    arms=ARMS+(('exactb',) if case[0]==9 else ())
    order=arms[rotation%len(arms):]+arms[:rotation%len(arms)]; vs={};rows={}
    for a in order: vs[a],rows[a]=timed(case,seed,a)
    return dict(seed=seed,order=list(order),arms=rows,spatial={a:err(vs['full'],vs[a]) for a in arms if a!='full'},numerical={str(r):err(vs[f'f{r}'],vs[f'b{r}']) for r in RADII})

def cohort_summary(rows):
    result={}
    for a in rows[0]['arms']:
        y=np.array([np.mean(row['arms'][a]['means'],axis=0) for row in rows]);s=[row['arms'][a]['s'] for row in rows]
        result[a]=dict(median_s=float(np.median(s)),speedup=float(np.median([row['arms']['full']['s']/row['arms'][a]['s'] for row in rows])),max_sd=float(y.std(0,ddof=1).max()),root_max=max((row['spatial'][a]['root_max'] for row in rows),default=0) if a!='full' else 0.,panel_max=max((row['spatial'][a]['panel_max'] for row in rows),default=0) if a!='full' else 0.)
    return result

def main():
    st=time.perf_counter();check_pins();timed(CASES[0],1600000,'full',1);timed(CASES[0],1600001,'b2',1);timed(CASES[0],1600002,'adapt',1); warm=time.perf_counter()-st;results=[]
    for i,c in enumerate(CASES):
        cohorts=[]
        for h in range(2):
            rows=[panel(c,1610000+i*10000+h*1000+r,(i+h*4+r)%11) for r in range(REPS)];s=cohort_summary(rows);cohorts.append(dict(rows=rows,summary=s));print(c,h,[(a,round(s[a]['speedup'],3),round(s[a]['root_max'],6)) for a in ('b2','b3','b4','b6','adapt')],flush=True)
        results.append(dict(case=c,cohorts=cohorts))
        record=dict(base=BASE,pins=PINS,obs=OBS,config=dict(dt=DT,k=K,m=M,reps=REPS,tol=TOL,radii=RADII),cases=results,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),python=sys.version,numpy=np.__version__)
        (ROOT/'receipts/run.json').write_text(json.dumps(record,allow_nan=False,separators=(',',':'))+'\n')
    print('done',time.perf_counter()-st,flush=True)
if __name__=='__main__':main()
