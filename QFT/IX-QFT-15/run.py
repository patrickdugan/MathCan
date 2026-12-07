from pathlib import Path
import sys, time, json, resource, platform, hashlib, importlib.util
from backward import *
from gym import draw
from response import params, tangent, OBS
ROOT=Path(__file__).resolve().parent
BASE='601fbbbfd770f97b4b2610532a904bafe9830fac'
DT=1/64
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.),(3,.2,.4,4.),(5,.2,.4,4.),(25,.15,.4,8.)]
ARMS=('forward','dense','symmetric'); FUNS=(forward,backward,symmetric)
PINS={'IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06','IX-QFT-12/experiment.py':'8150290b36908cf7915da88e8100742ce348b26d'}

def git_hash(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def check_pins():
    for f,h in PINS.items(): assert git_hash((ROOT.parent/f).read_bytes())==h, f

def nodes(t,k):
    steps=round(t/DT); assert steps%(2*k)==0
    return np.arange(1,2*k,2,dtype=np.int64)*(steps//(2*k))

def timed(case,k,m,seed,arm):
    n,l,J,t=case; start=time.perf_counter(); x,p,_=draw(n,m,seed); j,sites,*_=params(n); idx=nodes(t,k)
    a=FUNS[arm](x,p,t,DT,l,J,j,sites,idx); mean=a.mean(axis=1); elapsed=time.perf_counter()-start
    assert np.isfinite(a).all()
    return a,dict(s=elapsed,means=mean.tolist(),max_abs=np.max(np.abs(a),axis=(0,1)).tolist())

def compare(a,b):
    delta=np.abs(a-b); return dict(max_abs=float(delta.max()),scaled=float(np.max(delta/np.maximum(1,np.abs(a)))),per_observable=delta.max(axis=(0,1)).tolist())

def panel(case,k,m,seed,shift):
    vals={}; rows={}
    for a in [(shift+b)%3 for b in range(3)]: vals[a],rows[ARMS[a]]=timed(case,k,m,seed,a)
    err={ARMS[a]:compare(vals[0],vals[a]) for a in (1,2)}
    return dict(seed=seed,k=k,m=m,arms=rows,errors=err,order=[ARMS[(shift+b)%3] for b in range(3)])

@njit(cache=True)
def coord_reference(X,h,l,J,j,sites,idx):
    out=np.zeros((len(idx),len(sites),2,3))
    for a in range(len(idx)):
        for b in range(len(sites)):
            dx,dp=tangent(X[idx[a]:],h,l,J,sites[b]); out[a,b,0]=dx[:,j];out[a,b,1]=dp[:,j]
    return out

def get_legacy():
    spec=importlib.util.spec_from_file_location('qft12_pinned',ROOT.parent/'IX-QFT-12/experiment.py'); mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod

def audit(case,seed,legacy):
    n,l,J,t=case; x,p,_=draw(n,1,seed);j,sites,*_=params(n);idx=nodes(t,128);X,pf,h=path(x[0],p[0],t,DT,l,J)
    ids=np.concatenate((np.array([0]),idx,np.array([len(X)-1]))); expected=coord_reference(X,h,l,J,j,sites,ids)
    results={}
    for name,fn in [('dense',sweep),('symmetric',sym_sweep)]:
        v=fn(X,h,l,J,j,sites,ids); dif=abs(v-expected)
        results[name]={'coord_max':float(dif.max()),'coord_scaled':float((dif/np.maximum(1,abs(expected))).max()),'by_order':dif.max(axis=(0,1,2)).tolist()}
    f=forward(x,p,t,DT,l,J,j,sites,idx); b=legacy.call(case,x,p,idx[None,:]); harmonic={}
    for a,fn in zip(ARMS,FUNS): harmonic[a]=float(np.max(np.abs(fn(x,p,t,DT,0.,J,j,sites,idx))))
    d=2*n
    return dict(seed=seed,coords=results,coord_comparisons=int(expected.size),legacy=compare(f,b),harmonic=harmonic,tensor_bytes=8*(d+d*d+d*d*d),trajectory_bytes=8*(round(t/DT)+1)*n,coord_output_bytes=8*len(ids)*len(sites)*2*3)

def main():
    start=time.perf_counter();check_pins();legacy=get_legacy();
    panel(CASES[4],128,1,1500000,0); audit(CASES[4],1500001,legacy)
    warm=time.perf_counter()-start; results=[]
    for i,case in enumerate(CASES):
        rows=[panel(case,128,2 if i==6 else 4,1510000+100*i+r,r%3) for r in range(2 if i==6 else 4)]
        a=audit(case,1520000+i,legacy)
        ratio={arm:float(np.median([r['arms']['forward']['s']/r['arms'][arm]['s'] for r in rows])) for arm in ARMS[1:]}
        print('case',case,'ratios',ratio,'max scaled',max(r['errors'][arm]['scaled'] for r in rows for arm in ARMS[1:]),'coord',max(v['coord_scaled'] for v in a['coords'].values()),flush=True)
        results.append(dict(case=case,rows=rows,audit=a,ratio=ratio))
    cross=[]
    for i in (0,1,3):
        for k in (1,8,32):
            rows=[panel(CASES[i],k,2,1530000+10000*i+100*k+r,r) for r in range(3)]
            ratio={arm:float(np.median([r['arms']['forward']['s']/r['arms'][arm]['s'] for r in rows])) for arm in ARMS[1:]}
            cross.append(dict(case=CASES[i],k=k,rows=rows,ratio=ratio));print('cross',i,k,ratio,flush=True)
    data=dict(base=BASE,observables=OBS,dt=DT,pins=PINS,cases=results,cross=cross,warm_s=warm,elapsed_s=time.perf_counter()-start,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,python=sys.version,numpy=np.__version__,platform=platform.platform(),gate={a:all(r['ratio'][a]>=2 for r in results[:4]) for a in ARMS[1:]})
    (ROOT/'receipts/run.json').write_text(json.dumps(data,allow_nan=False,separators=(',',':'))+'\n')
if __name__=='__main__':main()
