"""IX-QFT-22: three-level spatial correction; pinned inherited kernels."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,gzip,hashlib,importlib.util,itertools,json,platform,resource,sys,time
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
PARENT='46d5742c74e5ed71a720f578baf1efa63628a2b0'
PINS={'IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1'}
PREFIX='c8a01d10211467144c4b31ed23cfbc2b84fe25a46c1109738fd087d140736e95'
MODES={}
for p,h in PINS.items():
 b=(ROOT.parent/p).read_bytes();actual=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 if actual==h:MODES[p]='full_git_blob'
 elif p=='IX-QFT-19/run.py' and hashlib.sha256(b).hexdigest()==PREFIX:MODES[p]='exact_evaluate_prefix'
 else:raise ValueError('pin mismatch '+p)
spec=importlib.util.spec_from_file_location('ix19',ROOT.parent/'IX-QFT-19/run.py');E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
ARMS=('single','block','w5r4','w7r8','ml');LEVELS=('g5','d75','df7');GRID=((16,32,64,128),(4,8,16,32),(2,4,8,16))
CASES=[(n,l,J,t) for n in (129,257) for l,J,t in ((.15,.4,8.),(.20,.48,12.))];REPS=24;BOOT=2000

def seed(i,phase,k):return 220000000+i*1000000+phase*100000+k

@E.njit(cache=True)
def fused(x,p,idx,t,l,J,kind):
 n=x.shape[1];j=n//2;v=np.zeros((len(x),7));a=np.zeros_like(v);b=np.zeros_like(v)
 # kind 0=G5, 1=G7-G5, 2=F-G7, 3=F, 4=F-G5, 5=G7
 for k in range(len(x)):
  X,pf,h=E.path(x[k],p[k],t,E.DT,l,J);q=idx[k]
  if kind in (0,1,4):a[k]=E.paired(X,pf,h,t,l,J,j,j-2,j+3,q)
  if kind in (1,2,5):b[k]=E.paired(X,pf,h,t,l,J,j,j-3,j+4,q)
  if kind in (2,3,4):v[k]=E.paired(X,pf,h,t,l,J,j,0,n,q)
  if kind==0:v[k]=a[k]
  elif kind==1:v[k]=b[k]-a[k]
  elif kind==2:a[k]=b[k];b[k]=v[k];v[k]=b[k]-a[k]
  elif kind==4:b[k]=v[k];v[k]=b[k]-a[k]
  elif kind==5:v[k]=b[k]
 return v,a,b

def inputs(case,m,s):
 n,l,J,t=case;x,p,u=E.draw(n,m,s);idx=(2*np.minimum((E.K*u).astype(np.int64),E.K-1)+1)*(round(t/E.DT)//(2*E.K));return x,p,idx

def evaluate(case,m,s,kind):
 x,p,idx=inputs(case,m,s);return fused(x,p,idx,case[3],case[1],case[2],kind)

def measure(case,m,s,kind,raw=False):
 st=time.perf_counter();v,a,b=evaluate(case,m,s,kind);elapsed=time.perf_counter()-st
 assert all(np.isfinite(z).all() for z in (v,a,b));r=dict(m=m,seed=s,kind=kind,s=elapsed,y=v.mean(0).tolist(),tail=float(np.abs(v).max()))
 if raw:r.update(v=v.tolist(),lo=a.tolist(),hi=b.tolist())
 return r

def panel(case,arm,q,s):
 st=time.perf_counter();m=q.get('m',[]);rs=[]
 if arm=='single':rs=[measure(case,m[0],s,3)]
 elif arm=='block':rs=[measure(case,m[0],s+k,3) for k in range(m[1])]
 elif arm=='w5r4':rs=[measure(case,128,s,0),measure(case,4,s+8,4,True)]
 elif arm=='w7r8':rs=[measure(case,128,s,5),measure(case,8,s+8,2,True)]
 else:rs=[measure(case,m[k],s+8*k,k,k>0) for k in range(3)]
 v=np.array([r['y'] for r in rs]);y=v.mean(0) if arm=='block' else v.sum(0)
 return dict(parts=rs,y=y.tolist(),s=time.perf_counter()-st)

def choose(fit):
 anchor=sum(r['s'] for a in ('w5r4','w7r8') for r in fit[a]);fc=sum(r['s'] for r in fit['full']);lc=sum(r['s'] for a in LEVELS for r in fit[a]);target=max(np.median([r['s'] for r in fit[a]]) for a in ('w5r4','w7r8'))
 med={m:float(np.median([r['s'] for r in fit['full'] if r['m']==m])) for m in (4,8,16,32,64,128)};costs=[];vars=[]
 for a,grid in zip(LEVELS,GRID):
  lo,hi=grid[0],grid[-1];l=float(np.median([r['s'] for r in fit[a] if r['m']==lo]));h=float(np.median([r['s'] for r in fit[a] if r['m']==hi]));slope=max(1e-8,(h-l)/(hi-lo));inter=max(0.,l-slope*lo);costs.append({m:inter+slope*m for m in grid});v=np.asarray([r['v'] for r in fit[a] if r['m']==hi]);root=v.reshape(-1,7).var(0,ddof=1);vars.append({m:np.maximum(v[:,:m].mean(1).var(0,ddof=1),.1*root/m) for m in grid})
 opts=[]
 for m in itertools.product(*GRID):
  c=sum(costs[k][v] for k,v in enumerate(m));var=sum(vars[k][v] for k,v in enumerate(m));score=float(var.max()*(c+(anchor+lc)/REPS));opts.append((score,c,m))
 feasible=[x for x in opts if x[1]<=target];score,c,m=min(feasible) if feasible else min(opts,key=lambda x:(x[1],x[0],x[2]));sm=min(med,key=lambda m:(abs(med[m]-c),med[m],m));bm,bk=min(itertools.product((4,8,16,32),range(2,9)),key=lambda z:(abs(z[1]*med[z[0]]-c),z[1]*med[z[0]],z))
 q={'single':dict(m=[sm],pred_s=med[sm],fit_s=anchor+fc),'block':dict(m=[bm,bk],pred_s=bk*med[bm],fit_s=anchor+fc),'ml':dict(m=list(m),pred_s=c,fit_s=anchor+lc)}
 for a in ('w5r4','w7r8'):q[a]=dict(m=[128,4 if a=='w5r4' else 8],pred_s=float(np.median([r['s'] for r in fit[a]])),fit_s=anchor)
 budget=max(REPS*r['pred_s']+r['fit_s'] for r in q.values())
 for r in q.values():r['n']=max(REPS,min(64,round((budget-r['fit_s'])/r['pred_s'])))
 return dict(q=q,budget=budget,target=float(target),feasible=len(feasible),score=score)

def calibrate(case,i):
 rows={a:[] for a in ('full','w5r4','w7r8')+LEVELS};k=0
 for j in range(2):
  for m in (4,8,16,32,64,128):rows['full'].append(measure(case,m,seed(i,1,k),3));k+=1
  for a in ('w5r4','w7r8'):rows[a].append(panel(case,a,{},seed(i,1,k*32+1000)));k+=1
  for kind,(a,g) in enumerate(zip(LEVELS,GRID)):rows[a].append(measure(case,g[0],seed(i,1,k),kind));k+=1
 for j in range(8):
  for kind,(a,g) in enumerate(zip(LEVELS,GRID)):rows[a].append(measure(case,g[-1],seed(i,1,k),kind,True));k+=1
 st=time.perf_counter();alloc=choose(rows);opt=time.perf_counter()-st
 for r in alloc['q'].values():r['fit_s']+=opt
 return dict(rows=rows,allocation=alloc,opt_s=opt)

def stats(co,q):
 out={}
 for a in ARMS:
  y=np.array([r['y'] for r in co[a]]);n=len(y);v=y.var(0,ddof=1)/n;cost=sum(r['s'] for r in co[a])+q[a]['fit_s'];out[a]=dict(n=n,mean=y.mean(0).tolist(),mean_var=v.tolist(),max_var=float(v.max()),trace_var=float(v.sum()),cost=cost)
 c=out['ml'];out['vs']={}
 for a in ARMS[:-1]:
  b=out[a];ratio=b['cost']/c['cost'];out['vs'][a]=dict(eff=b['max_var']/c['max_var']*ratio,trace_eff=b['trace_var']/c['trace_var']*ratio,cost_ratio=ratio,matched=bool(.8<=ratio<=1.25))
 return out

def bootstrap(co,q,s,draws=BOOT):
 rng=np.random.default_rng(s);v={};cost={};point={};pc={}
 for a in ARMS:
  vv=[];tt=[];pv=[];pt=[]
  for h in co:
   y=np.array([r['y'] for r in h[a]]);t=np.array([r['s'] for r in h[a]]);n=len(y);ix=rng.integers(0,n,size=(draws,n));vv.append(y[ix].var(1,ddof=1)/n);tt.append(t[ix].sum(1)+q[a]['fit_s']);pv.append(y.var(0,ddof=1)/n);pt.append(t.sum()+q[a]['fit_s'])
  v[a]=np.mean(vv,0).max(1);cost[a]=np.sum(tt,0);point[a]=np.mean(pv,0).max();pc[a]=sum(pt)
 return {a:dict(eff=float(point[a]/point['ml']*pc[a]/pc['ml']),ci=np.quantile(v[a]/np.maximum(v['ml'],np.finfo(float).tiny)*cost[a]/cost['ml'],[.025,.975]).tolist()) for a in ARMS[:-1]}

def diagnostic(case,i):
 n,l,J,t=case;s=seed(i,4,0);x,p,idx=inputs(case,4,s);j=n//2;tim={a:0. for a in ('path','g5','g7','full')};v={a:[] for a in ('g5','g7','full')}
 for k in range(4):
  st=time.perf_counter();X,pf,h=E.path(x[k],p[k],t,E.DT,l,J);tim['path']+=time.perf_counter()-st
  for a,lo,hi in [('g5',j-2,j+3),('g7',j-3,j+4),('full',0,n)]:
   st=time.perf_counter();r=E.paired(X,pf,h,t,l,J,j,lo,hi,idx[k]);tim[a]+=time.perf_counter()-st;v[a].append(r)
 v={a:np.array(b) for a,b in v.items()};expect=[v['g5'],v['g7']-v['g5'],v['full']-v['g7'],v['full'],v['full']-v['g5'],v['g7']];errors=[float(np.abs(evaluate(case,4,s,k)[0]-z).max()) for k,z in enumerate(expect)];errors +=[float(np.abs(E.evaluate(case,4,s,w,k)[0]-z).max()) for w,k,z in [(5,0,expect[0]),(7,0,expect[5]),(5,1,expect[3]),(5,2,expect[4]),(7,2,expect[2])]];errors.append(float(np.abs(expect[0]+expect[1]+expect[2]-expect[3]).max()));assert max(errors)<1e-10
 return dict(seed=s,times=tim,errors=errors)

def gate(cases):
 return len(cases)==len(CASES) and all(all(v['eff']>=(2 if a in ARMS[:2] else 1) and (v['matched'] or a not in ARMS[:2]) for a,v in h['summary']['vs'].items()) for c in cases for h in c['cohorts']) and all(v['ci'][0]>1 for c in cases for v in c['bootstrap'].values())

def dump(p,r):
 tmp=p.with_suffix('.tmp');p.parent.mkdir(exist_ok=True,parents=True)
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(r,separators=(',',':'),allow_nan=False)+'\n').encode())
 tmp.replace(p)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--cases',type=int,nargs='+',default=list(range(4)));ap.add_argument('--output',type=Path,default=ROOT/'receipts/run.json.gz');args=ap.parse_args();assert len(set(args.cases))==len(args.cases) and all(0<=i<4 for i in args.cases)
 st=time.perf_counter()
 for k in range(6):measure(CASES[0],2,seed(0,0,k),k)
 diagnostic(CASES[0],99);warm=time.perf_counter()-st;r=dict(parent=PARENT,pins=PINS,pin_modes=MODES,obs=E.OBS,warm_s=warm,python=sys.version,numpy=np.__version__,platform=platform.platform(),cases=[],requested=args.cases)
 for i in args.cases:
  case=CASES[i];fit=calibrate(case,i);q=fit['allocation']['q'];print('fit',i,[(a,z['m'],z['n'],round(z['pred_s'],4),round(z['fit_s'],3)) for a,z in q.items()],flush=True);co=[]
  for h in range(2):
   rows={a:[] for a in ARMS}
   for j in range(max(z['n'] for z in q.values())):
    rot=(j+h)%5
    for a in ARMS[rot:]+ARMS[:rot]:
     if j<q[a]['n']:rows[a].append(panel(case,a,q[a],seed(i,2+h,j*100+20*ARMS.index(a))))
   sm=stats(rows,q);co.append(dict(rows=rows,summary=sm));print('cohort',i,h,{a:(round(v['eff'],4),round(v['cost_ratio'],4)) for a,v in sm['vs'].items()},flush=True)
  t0=time.perf_counter();diag=diagnostic(case,i);diag['elapsed_s']=time.perf_counter()-t0;boot=bootstrap([h['rows'] for h in co],q,seed(i,5,0));tails={a:[max(p['parts'][k]['tail'] for h in co for p in h['rows'][a]) for k in (range(1,3) if a=='ml' else (1,))] for a in ('ml','w5r4','w7r8')};r['cases'].append(dict(i=i,case=case,fit=fit,cohorts=co,bootstrap=boot,diagnostic=diag,tails=tails));r.update(elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,complete=len(r['cases'])==4,advance=gate(r['cases']));dump(args.output,r);print('done',i,'tails',tails,'diag',diag,'boot',boot,'elapsed',r['elapsed_s'],flush=True)
 print('complete',r['complete'],'advance',r['advance'],flush=True)
if __name__=='__main__':main()
