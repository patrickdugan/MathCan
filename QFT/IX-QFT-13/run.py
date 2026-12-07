"""IX-QFT-13: unbiased conditional time controls for the fixed-grid target."""
import sys, time, json, gzip, resource, platform, hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-12'))
from experiment import call, nodes, draw, params, estimates, DT, OBS, CASES
import numpy as np
BASE='c52ab5edab72ff6fd5f98f619de81c2b6d2bb50b'
ARMS=('joint','mirror','halfshift','cv2','cv3','cv7')
ROOTS={'joint':512,'mirror':256,'halfshift':256,'cv2':128,'cv3':128,'cv7':64}
EVALS={'joint':1,'mirror':2,'halfshift':2,'cv2':3,'cv3':4,'cv7':8}
REPS=12; AUDIT_ROOTS=16
PINNED={'IX-QFT-12/experiment.py':'8150290b36908cf7915da88e8100742ce348b26d','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06'}

def weights(k):
    a=np.rint(np.linspace(0,127,k)).astype(np.int64)
    W=np.stack([np.interp(np.arange(128),a,b) for b in np.eye(k)],axis=1)
    return a,W,W.mean(0)

def uniform(u): return np.minimum((128*u).astype(np.int64),127)

def indices(arm,U):
    if arm=='joint':return U[:,None]
    if arm=='mirror':return np.column_stack((U,127-U))
    if arm=='halfshift':return np.column_stack((U,(U+64)%128))
    a,_,_=weights(int(arm[2:]));return np.column_stack((U,np.broadcast_to(a,(len(U),len(a)))))

def reduce(arm,U,v):
    if arm in ('joint','mirror','halfshift'):return v.mean(1)
    _,W,w=weights(int(arm[2:]));return v[:,0]+np.einsum('rk,rko->ro',w[None,:]-W[U],v[:,1:])

def panel(case,arm,seed):
    st=time.perf_counter(); m=ROOTS[arm]; x,p,u=draw(case[0],m,seed);U=uniform(u);idx=indices(arm,U)
    v=call(case,x,p,nodes(case[3],128)[idx]);g=reduce(arm,U,v); assert np.isfinite(g).all() and np.isfinite(v).all()
    y=g.mean(0); sd=g.std(0,ddof=1); ma=np.abs(g).max(0); eva=np.abs(v).max(0).max(0)
    return dict(seed=seed,roots=m,evals=idx.size,y=y.tolist(),root_sd=sd.tolist(),max_abs=ma.tolist(),eval_max=eva.tolist(),s=time.perf_counter()-st)

def summary(rows):
    out={}
    for a in ARMS:
        ps=[r['arms'][a] for r in rows]; v=np.array([r['y'] for r in ps]); var=v.var(0,ddof=1); s=sum(r['s'] for r in ps)
        out[a]=dict(mean=v.mean(0).tolist(),sd=np.sqrt(var).tolist(),max_sd=float(np.sqrt(var.max())),trace_var=float(var.sum()),sum_s=s,median_s=float(np.median([r['s'] for r in ps])))
    q=out['joint']
    for p in out.values():
        p['eff']=q['max_sd']**2*q['sum_s']/(p['max_sd']**2*p['sum_s']);p['trace_eff']=q['trace_var']*q['sum_s']/(p['trace_var']*p['sum_s'])
    return out

def enumerate_arms(v,arm):
    # Enumerate every possible U on the same set of initial roots.
    if arm=='joint':return v.copy()
    if arm=='mirror':return (v+v[:,::-1])/2
    if arm=='halfshift':return (v+np.roll(v,64,axis=1))/2
    a,W,w=weights(int(arm[2:]));g=np.einsum('uk,rko->ruo',W,v[:,a]);bar=np.einsum('k,rko->ro',w,v[:,a]);return v-g+bar[:,None,:]

def audit(case,seed):
    x,p,u=draw(case[0],AUDIT_ROOTS,seed); idx=np.broadcast_to(nodes(case[3],128),(len(x),128)).copy();v=call(case,x,p,idx);g=v.mean(1); stats={}
    for a in ARMS:
        z=enumerate_arms(v,a); U=uniform(u); actual=reduce(a,U,v[np.arange(len(x))[:,None],indices(a,U)]);
        stats[a]=dict(mean_gap=float(np.abs(z.mean(1)-g).max()),reduce_gap=float(np.abs(actual-z[np.arange(len(x)),U]).max()),conditional_var=z.var(1).mean(0).tolist())
    # Store exact per-root enumerations for independently replayable algebra audit.
    return dict(seed=seed,values=v.tolist(),u=uniform(u).tolist(),stats=stats)

def main():
    st=time.perf_counter()
    for a in ARMS:panel(CASES[0],a,10000+ARMS.index(a))
    warm=time.perf_counter()-st; cases=[]
    for i,c in enumerate(CASES):
        a=audit(c,13000000+i); print('audit',i,[(a0,round(sum(a['stats'][a0]['conditional_var'])/sum(a['stats']['joint']['conditional_var']),4)) for a0 in ARMS],flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                shift=r%len(ARMS);row={'arms':{}}
                for arm in ARMS[shift:]+ARMS[:shift]:row['arms'][arm]=panel(c,arm,13100000+100000*i+10000*h+100*r+ARMS.index(arm))
                rows.append(row)
            s=summary(rows);cohorts.append(dict(rows=rows,summary=s));print('case',i,'cohort',h,[(a0,round(s[a0]['eff'],3)) for a0 in ARMS],flush=True)
        cases.append(dict(case=c,audit=a,cohorts=cohorts))
        record=dict(base=BASE,observables=OBS,config=dict(arms=ARMS,roots=ROOTS,evals=EVALS,reps=REPS,audit_roots=AUDIT_ROOTS,dt=DT),cases=cases,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),numpy=np.__version__)
        with gzip.GzipFile(filename=str(ROOT/'receipts/run.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(record,separators=(',',':'),allow_nan=False)+'\n').encode())
if __name__=='__main__':main()
