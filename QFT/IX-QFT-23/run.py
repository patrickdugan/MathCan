"""IX-QFT-23 protected spatial allocation: independent audit and fresh cohorts."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,gzip,hashlib,importlib.util,itertools,json,multiprocessing as mp,platform,sys,time
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
PARENT='21ac8fb090dd77d9e00d08a38d28612c4d4ca487'
PINS={'IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3'}
PREFIX='c8a01d10211467144c4b31ed23cfbc2b84fe25a46c1109738fd087d140736e95'
for p,h in PINS.items():
 b=(ROOT.parent/p).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h or (p.endswith('19/run.py') and hashlib.sha256(b).hexdigest()==PREFIX),p
spec=importlib.util.spec_from_file_location('ix19',ROOT.parent/'IX-QFT-19/run.py');E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
WIDTHS=(7,9);RS=(2,4,8,16);SIZES=(4,8,16,32,64,128);N=32;AUDITS=24;AM=64;BOOT=2000
CV=tuple(f'w{w}r{r}' for w in WIDTHS for r in RS);BASE=('single','block');ARMS=BASE+CV;REF='w7r8'
CASES=[(n,l,J,t) for n in (129,257) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
def seed(i,p,k):return 230000000+i*1000000+p*100000+k

def sample(case,m,s,w,k,raw=False):
 st=time.perf_counter();v,f,g=E.evaluate(case,m,s,w,k);elapsed=time.perf_counter()-st
 assert np.isfinite(v).all();d=dict(m=m,seed=s,w=w,k=k,s=elapsed,y=v.mean(0).tolist(),tail=float(np.abs(v).max()))
 if raw:d.update(v=v.tolist(),f=f.tolist(),g=g.tolist())
 return d

def audit(case,i):
 n,l,J,t=case;j=n//2;rows=[];tim={a:0. for a in ('draw','path','g7','g9','full')}
 for p in range(AUDITS):
  s=seed(i,1,p);st=time.perf_counter();x,ps,u=E.draw(n,AM,s);idx=(2*np.minimum((E.K*u).astype(np.int64),E.K-1)+1)*(round(t/E.DT)//(2*E.K));tim['draw']+=time.perf_counter()-st;z={a:[] for a in ('g7','g9','full')}
  for a in range(AM):
   st=time.perf_counter();X,pf,h=E.path(x[a],ps[a],t,E.DT,l,J);tim['path']+=time.perf_counter()-st
   for name,lo,hi in [('g7',j-3,j+4),('g9',j-4,j+5),('full',0,n)]:
    st=time.perf_counter();v=E.paired(X,pf,h,t,l,J,j,lo,hi,idx[a]);tim[name]+=time.perf_counter()-st;z[name].append(v.tolist())
  rows.append(dict(seed=s,**z))
 f=np.asarray(rows[0]['full']);errors=[]
 for w in WIDTHS:
  v,ff,g=E.evaluate(case,AM,rows[0]['seed'],w,2);gg=np.asarray(rows[0][f'g{w}']);errors.extend(float(np.max(np.abs(a-b))) for a,b in ((f,ff),(gg,g),(f-gg,v)))
 assert max(errors)<1e-10
 return dict(rows=rows,times=tim,errors=errors,summary=audit_stats(rows))

def audit_stats(rows):
 f=np.concatenate([r['full'] for r in rows]);fv=f.var(0,ddof=1);out={}
 for w in WIDTHS:
  d=np.array([np.asarray(r['full'])-np.asarray(r[f'g{w}']) for r in rows]);flat=d.reshape(-1,7);a=np.abs(flat).ravel();v=flat.var(0,ddof=1);top=max(1,int(np.ceil(.01*len(a))))
  out[str(w)]=dict(mean=flat.mean(0).tolist(),panel_se=(d.mean(1).std(0,ddof=1)/np.sqrt(len(d))).tolist(),marginal_fraction=(v/np.maximum(fv,np.finfo(float).tiny)).tolist(),trace_fraction=float(v.sum()/fv.sum()),tail=float(a.max()),q99=float(np.quantile(a,.99)),top1_abs_fraction=float(np.sort(a)[-top:].sum()/max(a.sum(),np.finfo(float).tiny)))
 return out

def choose(rows):
 med=lambda z:float(np.median([r['s'] for r in z]));full={m:med([r for r in rows['full'] if r['m']==m]) for m in SIZES};fc=sum(r['s'] for r in rows['full']);q={}
 for w in WIDTHS:
  g=rows[f'g{w}'];fit=sum(r['s'] for r in g)+sum(r['s'] for r0 in RS for r in rows[f'w{w}r{r0}'])
  for r in RS:q[f'w{w}r{r}']=dict(m=[128,r],n=N,pred=med(g)+med(rows[f'w{w}r{r}']),fit=fit)
 target=float(np.median([N*r['pred']+r['fit'] for r in q.values()]))
 for a in BASE:
  options=[(m,1) for m in SIZES] if a=='single' else list(itertools.product((4,8,16,32),range(2,9)))
  m,k,n=min(((m,k,n) for m,k in options for n in range(24,65)),key=lambda z:(abs(fc+z[2]*z[1]*full[z[0]]-target),-z[2],z[0]*z[1],z[0],z[1]))
  q[a]=dict(m=[m,k],n=n,pred=k*full[m],fit=fc)
 return dict(q=q,target=target)

def calibrate(case,i):
 tasks=[('full',m,case[0],1) for m in SIZES]+[(f'g{w}',128,w,0) for w in WIDTHS]+[(f'w{w}r{r}',r,w,2) for w in WIDTHS for r in RS];rows={a:[] for a,_,_,_ in tasks};serial=0
 for p in range(3):
  rot=p*5
  for a,m,w,k in tasks[rot:]+tasks[:rot]:rows[a].append(sample(case,m,seed(i,2,serial),w,k));serial+=1
 st=time.perf_counter();alloc=choose(rows);opt=time.perf_counter()-st
 for r in alloc['q'].values():r['fit']+=opt
 return dict(rows=rows,allocation=alloc,opt_s=opt)

def cohort(case,i,h,q):
 rows={a:[] for a in ARMS};locals={str(w):[] for w in WIDTHS}
 for j in range(max(v['n'] for v in q.values())):
  s=seed(i,3+h,j*1000);order=WIDTHS if (j+h)%2==0 else WIDTHS[::-1]
  def base():
   for a in (BASE if (j+h)%2==0 else BASE[::-1]):
    if j>=q[a]['n']:continue
    m,k=q[a]['m'];bs=[sample(case,m,s+100*BASE.index(a)+k0,case[0],1) for k0 in range(k)];rows[a].append(dict(parts=bs,y=np.mean([b['y'] for b in bs],0).tolist(),s=sum(b['s'] for b in bs)))
  if (j+h)%2==0:base()
  if j<N:
   for w in order:
    off=300+200*WIDTHS.index(w);g=sample(case,128,s+off,w,0);locals[str(w)].append(g);rorder=RS[(j+h)%4:]+RS[:(j+h)%4]
    for r in rorder:
     a=f'w{w}r{r}';d=sample(case,r,s+off+10+RS.index(r),w,2,True);rows[a].append(dict(local_index=j,residual=d,y=(np.asarray(g['y'])+d['y']).tolist(),s=g['s']+d['s']))
  if (j+h)%2:base()
 return dict(rows=rows,locals=locals,summary=stats(rows,q))

def stats(rows,q):
 out={}
 for a in ARMS:
  z=rows[a];y=np.asarray([r['y'] for r in z]);n=len(z);v=y.var(0,ddof=1)/n;c=sum(r['s'] for r in z)+q[a]['fit'];out[a]=dict(n=n,mean=y.mean(0).tolist(),var=v.tolist(),max_var=float(v.max()),trace_var=float(v.sum()),cost=c)
 vs={}
 for a in CV:
  v=out[a];vs[a]={}
  for b in BASE+(() if a==REF else (REF,)):
   u=out[b];c=u['cost']/v['cost'];vs[a][b]=dict(eff=u['max_var']/v['max_var']*c,trace_eff=u['trace_var']/v['trace_var']*c,cost_ratio=c,matched=bool(.8<=c<=1.25))
 out['vs']=vs;return out

def bootstrap(co,q,s):
 rng=np.random.default_rng(s);var={a:[] for a in ARMS};cost={a:[] for a in ARMS};pv={a:[] for a in ARMS};pc={a:[] for a in ARMS}
 for h in co:
  idx={str(w):rng.integers(0,N,size=(BOOT,N)) for w in WIDTHS}
  for a in ARMS:
   z=h['rows'][a];y=np.asarray([r['y'] for r in z]);t=np.asarray([r['s'] for r in z]);n=len(y);ix=idx[a[1]] if a in CV else rng.integers(0,n,size=(BOOT,n));var[a].append(y[ix].var(1,ddof=1)/n);cost[a].append(t[ix].sum(1)+q[a]['fit']);pv[a].append(y.var(0,ddof=1)/n);pc[a].append(t.sum()+q[a]['fit'])
 v={a:np.mean(var[a],0).max(1) for a in ARMS};c={a:np.sum(cost[a],0) for a in ARMS};p={a:np.mean(pv[a],0).max()*sum(pc[a]) for a in ARMS}
 return {a:{b:dict(eff=float(p[b]/p[a]),ci=np.quantile(v[b]/np.maximum(v[a],np.finfo(float).tiny)*c[b]/c[a],[.025,.975]).tolist()) for b in BASE+(() if a==REF else (REF,))} for a in CV}

def gate(cases):
 return {a:bool(len(cases)==4 and all(all(v['eff']>=(2 if b in BASE else 1) and (v['matched'] or b not in BASE) for b,v in h['summary']['vs'][a].items()) for c in cases for h in c['cohorts']) and all(v['ci'][0]>1 for c in cases for v in c['bootstrap'][a].values())) for a in CV}

def dump(p,r):
 p.parent.mkdir(exist_ok=True,parents=True);tmp=p.with_suffix('.tmp')
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(r,separators=(',',':'),allow_nan=False)+'\n').encode())
 tmp.replace(p)

def work(i,cpu):
 if cpu is not None:os.sched_setaffinity(0,{cpu})
 st=time.perf_counter();case=CASES[i];a=audit(case,i);print('audit',i,a['summary'],flush=True);fit=calibrate(case,i);q=fit['allocation']['q'];print('fit',i,{k:(v['m'],v['n']) for k,v in q.items()},flush=True);co=[]
 for h in range(2):
  co.append(cohort(case,i,h,q));print('cohort',i,h,{a:tuple(round(v['eff'],3) for v in co[-1]['summary']['vs'][a].values()) for a in CV},flush=True)
 r=dict(parent=PARENT,i=i,case=case,audit=a,fit=fit,cohorts=co,bootstrap=bootstrap(co,q,seed(i,5,0)),elapsed=time.perf_counter()-st,cpu=cpu,platform=platform.platform(),python=sys.version,numpy=np.__version__);dump(ROOT/'receipts'/f'case{i}.json.gz',r);print('completed',i,'elapsed',r['elapsed'],flush=True)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--cases',type=int,nargs='+',default=list(range(4)));ap.add_argument('--serial',action='store_true');args=ap.parse_args();assert len(set(args.cases))==len(args.cases) and all(0<=i<4 for i in args.cases)
 st=time.perf_counter()
 for w in WIDTHS:
  for k in range(3):sample(CASES[0],2,seed(0,0,w*10+k),w,k)
 warm=time.perf_counter()-st;cpus=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else []
 if args.serial or len(cpus)<len(args.cases):
  for i in args.cases:work(i,None)
 else:
  ps=[mp.Process(target=work,args=(i,c)) for i,c in zip(args.cases,cpus)]
  for p in ps:p.start()
  for p in ps:p.join();assert p.exitcode==0,p.exitcode
 cases=[json.load(gzip.open(ROOT/'receipts'/f'case{i}.json.gz','rt')) for i in args.cases];r=dict(parent=PARENT,pins=PINS,obs=E.OBS,warm=warm,elapsed=time.perf_counter()-st,complete=set(args.cases)==set(range(4)),cases=cases,gate=gate(cases));dump(ROOT/'receipts/run.json.gz',r);print('gate',r['gate'],'wall',r['elapsed'],flush=True)
if __name__=='__main__':main()
