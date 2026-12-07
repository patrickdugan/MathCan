"""Exterior-forced response windows, paired conditional integral pilot."""
from pathlib import Path
import sys,os,time,json,hashlib,platform,resource,gzip
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-15'))
from backward import backward,forward,sweep,combine
from gym import draw,path,jet,njit
from response import OBS
import numpy as np
BASE='58304b9d7a4552c2183928c5abf64d6ed843eead'
PINS={'IX-QFT-15/backward.py':'d96307dc20a959c074311974107b1b92d5b24a4f','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06','IX-QFT-16/run.py':'fe89706003593309d2f461f7d911ab4acc7a7fc5'}
DT=1/64;K=128;M=4;REPS=4;RADII=(2,3,4,6,8);TOL=.005
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.),(33,.15,.4,4.),(65,.15,.4,8.)]
ARMS=('full',)+tuple(f'{k}{r}' for r in RADII for k in ('crop','force'))+('adapt',)
def git_hash(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def check_pins():
    for f,h in PINS.items():assert git_hash((ROOT.parent/f).read_bytes())==h,f

def nodes(t):
    s=round(t/DT);assert s%(2*K)==0
    return np.arange(1,2*K,2,dtype=np.int64)*(s//(2*K))

def limits(n,r):
    j=n//2;lo,hi=max(0,j-r),min(n,j+r+1)
    return lo,hi,j-lo,np.arange(j-2,j+3,dtype=np.int64)-lo

@njit(cache=True)
def prepare(x,p,t,dt,l,J):
    steps=max(1,int(np.ceil(t/dt)))
    X=np.empty((len(x),steps+1,x.shape[1]));P=np.empty_like(p)
    for a in range(len(x)):
        v,pf,h=path(x[a],p[a],t,dt,l,J);X[a]=v;P[a]=pf
    return X,P,t/steps

@njit(cache=True)
def forced_eval(X,P,h,t,l,J,j,sites,lo,hi,idx,use_back):
    out=np.zeros((len(X),len(idx),7))
    for a in range(len(X)):
        W=np.ascontiguousarray(X[a,:,lo:hi]);pf=np.ascontiguousarray(P[a,lo:hi])
        if use_back:
            out[a]=combine(W,pf,sweep(W,h,l,J,j,sites,idx),idx,t,l,j,sites)
        else:
            for b in range(len(idx)):
                q=idx[b]
                for i in sites:out[a,b]+=t*l/4*W[q,i]*jet(W[q:],pf,h,l,J,i,j)
    return out

def forced(case,prepared,r,idx,back=None):
    n,l,J,t=case;X,P,h=prepared;lo,hi,j,sites=limits(n,r);w=hi-lo
    if back is None:back=w<=9
    return forced_eval(X,P,h,t,l,J,j,sites,lo,hi,idx,back),w

def cropped(case,x,p,r,idx):
    n,l,J,t=case;lo,hi,j,sites=limits(n,r);w=hi-lo
    fn=backward if w<=9 else forward
    return fn(np.ascontiguousarray(x[:,lo:hi]),np.ascontiguousarray(p[:,lo:hi]),t,DT,l,J,j,sites,idx),w

def adaptive(case,prepared,idx):
    n=case[0];prev=None;used=[];screens=[]
    for r in (3,4,6,8):
        v,w=forced(case,prepared,r,idx);used.append(w)
        if w==n:return v,dict(w=w,used=used,screens=screens,reason='exact')
        a=v.mean(1)
        if prev is not None:
            gap=float(abs(a-prev).max());screens.append(gap)
            if gap<=TOL/2:return v,dict(w=w,used=used,screens=screens,reason='screen')
        prev=a
    v,w=forced(case,prepared,n//2,idx,False);used.append(w)
    return v,dict(w=w,used=used,screens=screens,reason='fallback')

def timed(case,seed,arm,m=M):
    st=time.perf_counter();n,l,J,t=case;x,p,_=draw(n,m,seed);idx=nodes(t);base_s=0.
    if arm=='full':
        v=forward(x,p,t,DT,l,J,n//2,np.arange(n//2-2,n//2+3,dtype=np.int64),idx);info=dict(w=n)
    elif arm.startswith('crop'):
        v,w=cropped(case,x,p,int(arm[4:]),idx);info=dict(w=w)
    else:
        s=time.perf_counter();prepared=prepare(x,p,t,DT,l,J);base_s=time.perf_counter()-s
        if arm=='adapt':v,info=adaptive(case,prepared,idx)
        else:v,w=forced(case,prepared,int(arm[5:]),idx);info=dict(w=w)
    means=v.mean(1);elapsed=time.perf_counter()-st;assert np.isfinite(v).all()
    return v,dict(s=elapsed,base_s=base_s,means=means.tolist(),max_abs=abs(v).max(axis=(0,1)).tolist(),**info)

def err(a,b):
    d=abs(a-b);roots=a.mean(1)-b.mean(1)
    return dict(point_max=float(d.max()),point_scaled=float((d/np.maximum(1,abs(a))).max()),root_max=float(abs(roots).max()),panel_max=float(abs(roots.mean(0)).max()),root_by_obs=abs(roots).max(0).tolist())

def panel(case,seed,rotation):
    q=rotation%len(ARMS);order=ARMS[q:]+ARMS[:q];vs={};rows={}
    for a in order:vs[a],rows[a]=timed(case,seed,a)
    return dict(seed=seed,order=list(order),arms=rows,spatial={a:err(vs['full'],vs[a]) for a in ARMS if a!='full'},path_effect={str(r):err(vs[f'force{r}'],vs[f'crop{r}']) for r in RADII})

def cohort_summary(rows):
    result={}
    for a in ARMS:
        y=np.array([np.mean(row['arms'][a]['means'],axis=0) for row in rows]);s=[row['arms'][a]['s'] for row in rows]
        result[a]=dict(median_s=float(np.median(s)),speedup=float(np.median([row['arms']['full']['s']/row['arms'][a]['s'] for row in rows])),base_fraction=float(np.median([row['arms'][a]['base_s']/row['arms'][a]['s'] for row in rows])),max_sd=float(y.std(0,ddof=1).max()),root_max=max((row['spatial'][a]['root_max'] for row in rows),default=0) if a!='full' else 0.,panel_max=max((row['spatial'][a]['panel_max'] for row in rows),default=0) if a!='full' else 0.)
    return result

def main():
    st=time.perf_counter();check_pins()
    for a in ('full','crop2','force2','force6','adapt'):timed(CASES[1],1700000,a,1)
    warm=time.perf_counter()-st;results=[]
    for i,c in enumerate(CASES):
        cohorts=[]
        for h in range(2):
            rows=[panel(c,1710000+i*10000+h*1000+r,(i*2+h*4+r)%len(ARMS)) for r in range(REPS)];s=cohort_summary(rows);cohorts.append(dict(rows=rows,summary=s));print(c,h,[(a,round(s[a]['speedup'],3),round(s[a]['root_max'],7)) for a in ('force2','force3','force4','force6','force8','adapt')],flush=True)
        results.append(dict(case=c,cohorts=cohorts))
        record=dict(base=BASE,pins=PINS,obs=OBS,config=dict(dt=DT,k=K,m=M,reps=REPS,tol=TOL,radii=RADII,arms=ARMS),cases=results,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),python=sys.version,numpy=np.__version__)
        with gzip.GzipFile(filename=str(ROOT/'receipts/run.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(record,allow_nan=False,separators=(',',':'))+'\n').encode())
    print('done',time.perf_counter()-st,flush=True)
if __name__=='__main__':main()
