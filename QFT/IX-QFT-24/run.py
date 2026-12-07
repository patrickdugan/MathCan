"""IX-QFT-24: protected large-chain confirmation, pinned IX-QFT-23 evaluator."""
import os, sys, hashlib, importlib.util, itertools, time, gzip, json, argparse, multiprocessing as mp, platform
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PARENT='baa0559f72a4aafa2f1740bff739de6aa89dc446'
p=ROOT.parent/'IX-QFT-23/run.py';b=p.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='669611c8e07e03e6c794e46b0f7445d66d5836e3'
spec=importlib.util.spec_from_file_location('ix23',p);R=importlib.util.module_from_spec(spec);sys.modules['ix23']=R;spec.loader.exec_module(R)
np=R.np;E=R.E
CV=('w7r2','w7r8','w9r2');BASE=R.BASE;ARMS=BASE+CV;REF='w7r8';N=64;AUDITS=16;AM=128;FM=32;WR={7:(2,8),9:(2,)}
CASES=[(n,l,J,t) for n in (129,257,513) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
def seed(i,p,k):return 240000000+i*1000000+p*100000+k
R.CV=CV;R.ARMS=ARMS;R.N=N;R.BOOT=4000

def tasks(case):return [('full',m,case[0],1) for m in R.SIZES]+[(f'g{w}',128,w,0) for w in WR]+[(f'w{w}r{r}',r,w,2) for w,rs in WR.items() for r in rs]

def choose(rows):
 med=lambda z:float(np.median([r['s'] for r in z]));full={m:med([r for r in rows['full'] if r['m']==m]) for m in R.SIZES};fc=sum(r['s'] for r in rows['full']);q={}
 for w,rs in WR.items():
  g=rows[f'g{w}'];fit=sum(r['s'] for r in g)+sum(r['s'] for r0 in rs for r in rows[f'w{w}r{r0}'])
  for r in rs:q[f'w{w}r{r}']=dict(m=[128,r],n=N,pred=med(g)+med(rows[f'w{w}r{r}']),fit=fit)
 target=float(np.median([N*z['pred']+z['fit'] for z in q.values()]))
 for a in BASE:
  opts=[(m,1) for m in R.SIZES] if a=='single' else list(itertools.product((4,8,16,32),range(2,9)))
  m,k,n=min(((m,k,n) for m,k in opts for n in range(64,129)),key=lambda z:(abs(fc+z[2]*z[1]*full[z[0]]-target),-z[0]*z[1],-z[2],z))
  q[a]=dict(m=[m,k],n=n,pred=k*full[m],fit=fc)
 return dict(q=q,target=target)

def calibrate(case,i):
 ts=tasks(case);rows={a:[] for a,_,_,_ in ts};serial=0
 for p in range(3):
  rot=p*3
  for a,m,w,k in ts[rot:]+ts[:rot]:rows[a].append(R.sample(case,m,seed(i,2,serial),w,k));serial+=1
 st=time.perf_counter();alloc=choose(rows);opt=time.perf_counter()-st
 for z in alloc['q'].values():z['fit']+=opt
 return dict(rows=rows,allocation=alloc,opt_s=opt)

def cohort(case,i,h,q):
 rows={a:[] for a in ARMS};locals={str(w):[] for w in WR}
 for j in range(max(v['n'] for v in q.values())):
  s=seed(i,3+h,j*100);order=tuple(WR) if (j+h)%2==0 else tuple(WR)[::-1]
  def base():
   for a in (BASE if (j+h)%2==0 else BASE[::-1]):
    if j>=q[a]['n']:continue
    m,k=q[a]['m'];bs=[R.sample(case,m,s+10*BASE.index(a)+k0,case[0],1) for k0 in range(k)];rows[a].append(dict(parts=bs,y=np.mean([b['y'] for b in bs],0).tolist(),s=sum(b['s'] for b in bs)))
  if (j+h)%2==0:base()
  if j<N:
   for w in order:
    off=30+20*(w==9);g=R.sample(case,128,s+off,w,0);locals[str(w)].append(g);rs=WR[w] if (j+h)%2==0 else WR[w][::-1]
    for r in rs:
     a=f'w{w}r{r}';d=R.sample(case,r,s+off+1+WR[w].index(r),w,2,True);rows[a].append(dict(local_index=j,residual=d,y=(np.asarray(g['y'])+d['y']).tolist(),s=g['s']+d['s']))
  if (j+h)%2:base()
 return dict(rows=rows,locals=locals,summary=R.stats(rows,q))

def audit_stats(rows):
 g={w:np.asarray([r[f'g{w}'] for r in rows]) for w in WR};p={w:z.mean(1) for w,z in g.items()};a=R.audit_stats([dict(full=r['full'],g7=r['g7'][:FM],g9=r['g9'][:FM]) for r in rows]);d=p[9]-p[7]
 var={k:z.var(0,ddof=1).tolist() for k,z in [('g7',p[7]),('g9',p[9]),('increment',d)]};trace={k:sum(z) for k,z in var.items()}
 return dict(residual=a,panel_var=var,panel_trace=trace,increment_fraction=trace['increment']/trace['g7'],g9_g7_ratio=trace['g9']/trace['g7'])

def audit(case,i):
 n,l,J,t=case;j=n//2;rows=[];tim={a:0. for a in ('draw','path','g7','g9','full')}
 for p in range(AUDITS):
  s=seed(i,1,p);st=time.perf_counter();x,ps,u=E.draw(n,AM,s);idx=(2*np.minimum((E.K*u).astype(np.int64),E.K-1)+1)*(round(t/E.DT)//(2*E.K));tim['draw']+=time.perf_counter()-st;z={a:[] for a in ('g7','g9','full')}
  for a in range(AM):
   st=time.perf_counter();X,pf,h=E.path(x[a],ps[a],t,E.DT,l,J);tim['path']+=time.perf_counter()-st
   for name,lo,hi in [('g7',j-3,j+4),('g9',j-4,j+5)]+([('full',0,n)] if a<FM else []):
    st=time.perf_counter();v=E.paired(X,pf,h,t,l,J,j,lo,hi,idx[a]);tim[name]+=time.perf_counter()-st;z[name].append(v.tolist())
  rows.append(dict(seed=s,**z))
 f=np.asarray(rows[0]['full']);err=[]
 for w in WR:
  v,ff,g=E.evaluate(case,FM,rows[0]['seed'],w,2);gg=np.asarray(rows[0][f'g{w}'][:FM]);err.extend(float(np.max(np.abs(a-b))) for a,b in ((f,ff),(gg,g),(f-gg,v)))
 assert max(err)<1e-10
 return dict(rows=rows,times=tim,errors=err,summary=audit_stats(rows))

def cell_gate(c):
 return {a:bool(all(all(v['eff']>=(2 if b in BASE else 1) and (v['matched'] or b not in BASE) for b,v in h['summary']['vs'][a].items()) for h in c['cohorts']) and all(v['ci'][0]>1 for v in c['bootstrap'][a].values())) for a in CV}

def gates(cases):
 g={str(c['i']):cell_gate(c) for c in cases};complete=set(g)==set(map(str,range(6)))
 return dict(cell=g,primary={'reference':complete and all(g[str(i)]['w7r2'] for i in (2,4)),'stress':complete and all(g[str(i)]['w9r2'] for i in (3,5))},global_gate={a:complete and all(v[a] for v in g.values()) for a in CV})

def work(i,cpu):
 if cpu is not None:os.sched_setaffinity(0,{cpu})
 st=time.perf_counter();case=CASES[i];a=audit(case,i);print('audit',i,a['summary']['increment_fraction'],a['summary']['g9_g7_ratio'],flush=True);fit=calibrate(case,i);q=fit['allocation']['q'];print('fit',i,{k:(v['m'],v['n']) for k,v in q.items()},flush=True);co=[]
 for h in range(2):
  co.append(cohort(case,i,h,q));print('cohort',i,h,{a:tuple(round(v['eff'],3) for v in co[-1]['summary']['vs'][a].values()) for a in CV},flush=True)
 r=dict(parent=PARENT,i=i,case=case,audit=a,fit=fit,cohorts=co,bootstrap=R.bootstrap(co,q,seed(i,5,0)),elapsed=time.perf_counter()-st,cpu=cpu,platform=platform.platform(),python=sys.version,numpy=np.__version__);R.dump(ROOT/'receipts'/f'case{i}.json.gz',r);print('completed',i,'elapsed',r['elapsed'],'gate',cell_gate(r),flush=True)

def worker(queue,cpu):
 for i in queue:work(i,cpu)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--cases',type=int,nargs='+',default=list(range(6)));ap.add_argument('--serial',action='store_true');args=ap.parse_args();assert len(set(args.cases))==len(args.cases) and all(0<=i<6 for i in args.cases)
 st=time.perf_counter()
 for w in WR:
  for k in range(3):R.sample(CASES[0],2,seed(0,0,w*10+k),w,k)
 warm=time.perf_counter()-st;cpus=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else [];order=sorted(args.cases,reverse=True)
 if args.serial or not cpus:worker(order,None)
 else:
  k=min(4,len(cpus),len(order));ps=[mp.Process(target=worker,args=(order[j::k],cpus[j])) for j in range(k)]
  for p in ps:p.start()
  for p in ps:p.join();assert p.exitcode==0,p.exitcode
 cases=[json.load(gzip.open(ROOT/'receipts'/f'case{i}.json.gz','rt')) for i in sorted(args.cases)];r=dict(parent=PARENT,pins=R.PINS,obs=E.OBS,warm=warm,elapsed=time.perf_counter()-st,complete=set(args.cases)==set(range(6)),cases=cases,gate=gates(cases));R.dump(ROOT/'receipts/run.json.gz',r);print('gate',r['gate'],'wall',r['elapsed'],flush=True)
if __name__=='__main__':main()
