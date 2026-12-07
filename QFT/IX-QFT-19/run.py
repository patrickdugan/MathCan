"""IX-QFT-19: unbiased sparse spatial control variates."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import sys,time,json,gzip,math,hashlib,resource,platform
import numpy as np
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-06'))
from gym import draw,path,jet,njit,OBS
BASE='90f9c25e300394b950ee3db871c85e8c5dbb75ed'
PINS={'IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06','IX-QFT-12/experiment.py':'8150290b36908cf7915da88e8100742ce348b26d','IX-QFT-17/run.py':'328b39d8afe59969d6c1ca3724e94f79fb29223a','IX-QFT-18/run.py':'fb783399d476acd24869cbff5cf63b6483f8cd65'}
DT=1/64;K=128;M=32;FIT=6;REPS=12;TARGET=.12;AUDITS=8;AM=128
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.),(65,.15,.4,8.)]
ARMS=('mirror','single','cv5','cv7'); BASELINES=ARMS[:2]; CVS=ARMS[2:]
def check_pins():
    for p,h in PINS.items():
        b=(ROOT.parent/p).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,p
@njit(cache=True)
def paired(X,pf,h,t,l,J,j,lo,hi,q):
    W=np.ascontiguousarray(X[:,lo:hi]);v=np.ascontiguousarray(pf[lo:hi]);out=np.zeros(7)
    steps=len(X)-1
    for node in (q,steps-q):
        for i in range(j-2,j+3):
            out+=t*l/8*X[node,i]*jet(W[node:],v,h,l,J,i-lo,j-lo)
    return out
@njit(cache=True)
def calc(x,p,idx,t,l,J,w,kind):
    n=x.shape[1];j=n//2;lo=max(0,j-w//2);hi=min(n,j+w//2+1);out=np.zeros((len(x),7));local=np.zeros_like(out);full=np.zeros_like(out)
    for a in range(len(x)):
        X,pf,h=path(x[a],p[a],t,DT,l,J);q=idx[a]
        if kind!=0:full[a]=paired(X,pf,h,t,l,J,j,0,n,q)
        if kind!=1:local[a]=paired(X,pf,h,t,l,J,j,lo,hi,q)
        if kind==0:out[a]=local[a]
        elif kind==1:out[a]=full[a]
        else:out[a]=full[a]-local[a]
    return out,full,local

def evaluate(case,m,seed,w,kind):
    n,l,J,t=case;x,p,u=draw(n,m,seed);idx=(2*np.minimum((K*u).astype(np.int64),K-1)+1)*(round(t/DT)//(2*K));return calc(x,p,idx,t,l,J,w,kind)
def block(case,m,seed,w,kind,raw=False):
    st=time.perf_counter();v,f,g=evaluate(case,m,seed,w,kind);assert np.isfinite(v).all();row=dict(seed=seed,m=m,y=v.mean(0).tolist(),s=time.perf_counter()-st)
    if raw:row.update(v=v.tolist(),full=f.tolist(),local=g.tolist())
    return row

def allocation(vg,vr,cg,cr,fitcost):
    budget=max(cg+cr,TARGET-fitcost/REPS);best=None
    vg=np.maximum(vg,1e-24);vr=np.maximum(vr,1e-24)
    for r in range(1,min(128,int(budget/cr))+1):
        g=min(128,int((budget-r*cr)/cg+1e-10))
        if g<1:continue
        val=float(np.max(vg/g+vr/r)/M);key=(val,-(g*cg+r*cr),g,r)
        if best is None or key<best:best=key
    return (1,1) if best is None else (best[2],best[3])

def fit_summary(rows):
    b=rows['mirror'];c=float(np.median([r['s'] for r in b]));cost=sum(r['s'] for r in b);budget=max(c,TARGET-cost/REPS)
    out={'mirror':dict(blocks=max(1,min(128,round(budget/c))),fit_s=cost,block_s=c),'single':dict(m=int(2**np.clip(round(math.log2(M*budget/c)),3,11)),fit_s=cost,block_s=c)}
    for a in CVS:
        g=rows[a+'_g'];r=rows[a+'_r'];cg=float(np.median([x['s'] for x in g]));cr=float(np.median([x['s'] for x in r]));fs=sum(x['s'] for x in g+r);vg=np.concatenate([np.array(x['v']) for x in g]).var(0,ddof=1);vr=np.concatenate([np.array(x['v']) for x in r]).var(0,ddof=1);ng,nr=allocation(vg,vr,cg,cr,fs)
        out[a]=dict(g_blocks=ng,r_blocks=nr,fit_s=fs,cg=cg,cr=cr,vg=vg.tolist(),vr=vr.tolist())
    return out

def fit(case,i):
    rows={a:[] for a in ('mirror','cv5_g','cv5_r','cv7_g','cv7_r')}
    for k in range(FIT):
        for j,a in enumerate(rows):
            w=case[0] if a=='mirror' else int(a[2]);kind=1 if a=='mirror' else 0 if a.endswith('_g') else 2
            rows[a].append(block(case,M,19000000+i*100000+k*100+j,w,kind,True))
    st=time.perf_counter();s=fit_summary(rows);opt_s=time.perf_counter()-st
    # Charge complete optimization overhead conservatively to every arm, in addition to component measurements.
    for a in ARMS:s[a]['fit_s']+=opt_s
    return dict(rows=rows,summary=s,opt_s=opt_s)

def panel(case,a,cal,seed):
    st=time.perf_counter();q=cal[a];rows=[];rr=[]
    if a=='single':rows=[block(case,q['m'],seed,case[0],1)]
    elif a=='mirror':rows=[block(case,M,seed+k,case[0],1) for k in range(q['blocks'])]
    else:
        w=int(a[2]);rows=[block(case,M,seed+k,w,0) for k in range(q['g_blocks'])];rr=[block(case,M,seed+256+k,w,2) for k in range(q['r_blocks'])]
    g=np.mean([r['y'] for r in rows],axis=0);res=np.mean([r['y'] for r in rr],axis=0) if rr else np.zeros(7)
    return dict(y=(g+res).tolist(),g=g.tolist(),res=res.tolist(),g_blocks=rows,r_blocks=rr,s=time.perf_counter()-st)

def audit(case,i):
    rows=[]
    for k in range(AUDITS):
        seed=19100000+i*100000+k;rows.append(dict(seed=seed,cv5=block(case,AM,seed,5,2,True),cv7=block(case,AM,seed,7,2,True)))
    return dict(rows=rows,summary=audit_summary(rows))

def audit_summary(rows):
    f=np.concatenate([np.array(r['cv5']['full']) for r in rows]);means=np.array([np.mean(r['cv5']['full'],axis=0) for r in rows]);v=f.var(0,ddof=1);out=dict(mean=means.mean(0).tolist(),se=(means.std(0,ddof=1)/np.sqrt(len(means))).tolist(),var=v.tolist(),cvs={})
    for a in CVS:
        d=np.concatenate([np.array(r[a]['v']) for r in rows]);g=np.concatenate([np.array(r[a]['local']) for r in rows]);z=abs(d);top=np.sort(z,axis=0)[-math.ceil(.01*len(z)):].sum(0);out['cvs'][a]=dict(mean=d.mean(0).tolist(),res_var=d.var(0,ddof=1).tolist(),local_var=g.var(0,ddof=1).tolist(),trace_ratio=float(d.var(0,ddof=1).sum()/v.sum()),max_abs=float(z.max()),top_fraction=np.divide(top,z.sum(0),out=np.zeros(7),where=z.sum(0)>0).tolist(),corr=[float(np.corrcoef(f[:,j],g[:,j])[0,1]) for j in range(7)])
    return out

def summarize(rows,cal,ref):
    out={};mu=np.array(ref['mean'])
    for a in ARMS:
        p=[r['arms'][a] for r in rows];y=np.array([r['y'] for r in p]);v=y.var(0,ddof=1);ms=np.mean((y-mu)**2,axis=0);s=sum(r['s'] for r in p);fs=cal[a]['fit_s'];out[a]=dict(mean=y.mean(0).tolist(),var=v.tolist(),mse=ms.tolist(),max_var=float(v.max()),max_mse=float(ms.max()),trace_var=float(v.sum()),sum_s=s,fit_s=fs,total_s=s+fs)
    for a in CVS:
        q=out[a];q['versus']={}
        for b in BASELINES:
            r=out[b];cost=r['total_s']/q['total_s'];q['versus'][b]=dict(cost_ratio=cost,eff=r['max_var']/q['max_var']*cost,trace_eff=r['trace_var']/q['trace_var']*cost,ref_eff=r['max_mse']/q['max_mse']*cost,inference_eff=r['max_var']/q['max_var']*r['sum_s']/q['sum_s'])
    return out

def gate(cases):
    result={}
    for a in CVS:
        primary=[h['summary'][a]['versus'][b] for c in cases[:4] for h in c['cohorts'] for b in BASELINES];scale=[h['summary'][a]['versus'][b] for c in cases[4:] for h in c['cohorts'] for b in BASELINES];match=all(2/3<=h['summary'][a]['versus']['mirror']['cost_ratio']<=1.5 for c in cases for h in c['cohorts']);p=min(r['eff'] for r in primary);s=min(r['eff'] for r in scale);result[a]=dict(min_primary=p,min_scale=s,matched=bool(match),advance=bool(p>=2 and s>=1 and match))
    return result

def main():
    check_pins();st=time.perf_counter()
    for kind in (0,1,2):block(CASES[0],2,18999900+kind,5,kind)
    warm=time.perf_counter()-st;results=[];print('warm',warm,flush=True)
    for i,case in enumerate(CASES):
        fr=fit(case,i);cal=fr['summary'];print('fit',i,{a:{k:v for k,v in x.items() if k not in ('vg','vr')} for a,x in cal.items()},flush=True)
        ar=audit(case,i);print('audit',i,[(a,ar['summary']['cvs'][a]['trace_ratio'],ar['summary']['cvs'][a]['max_abs']) for a in CVS],flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                rot=(h+r)%len(ARMS);order=ARMS[rot:]+ARMS[:rot];arms={}
                for a in order:arms[a]=panel(case,a,cal,20000000+i*1000000+h*100000+r*4000+ARMS.index(a)*600)
                rows.append(dict(order=list(order),arms=arms))
            sm=summarize(rows,cal,ar['summary']);cohorts.append(dict(rows=rows,summary=sm));print('cohort',i,h,[(a,{b:tuple(round(v[k],3) for k in ('eff','ref_eff','cost_ratio')) for b,v in sm[a]['versus'].items()}) for a in CVS],flush=True)
        results.append(dict(case=case,fit=fr,audit=ar,cohorts=cohorts));rec=dict(base=BASE,pins=PINS,obs=OBS,config=dict(dt=DT,K=K,M=M,fit=FIT,reps=REPS,target=TARGET,audits=AUDITS,am=AM,arms=ARMS),cases=results,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),python=sys.version,numpy=np.__version__)
        if len(results)==len(CASES):rec['gate']=gate(results)
        tmp=ROOT/'receipts/run.tmp.gz'
        with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(rec,allow_nan=False,separators=(',',':'))+'\n').encode())
        tmp.replace(ROOT/'receipts/run.json.gz')
    print('gate',rec['gate'],'elapsed',rec['elapsed_s'],flush=True)
if __name__=='__main__':main()
