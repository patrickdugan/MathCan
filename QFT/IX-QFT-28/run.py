"""IX-QFT-28: frozen defensive discrete proposal and paired fresh comparisons."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import sys,time,hashlib,itertools,json,gzip,multiprocessing as mp,argparse,platform
from pathlib import Path
import numpy as np
from scipy.stats import qmc
from scipy.special import ndtri
ROOT=Path(__file__).resolve().parent
PARENT='54bbb1a6ba972f2ff1bb447101a29dadc8b8e7e7'
p=ROOT.parent/'IX-QFT-27/sweep.py';b=p.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='e5db17c31fa32f9ec2f3354d2d9b3f36e1995020'
sys.path.insert(0,str(p.parent));import sweep as S
E=S.E;B=2**30;N=32;BOOT=2000;SIZES=(4,8,16,32,64,128);LS=(16,32,64,128);BASE=('single','block');PAIR=(('p4','wp4'),('exact','wexact'));ARMS=BASE+('std',)+tuple(a for pair in PAIR for a in pair);GROUPS=BASE+('std','p4','exact');CANDS=('wp4','wexact');CASES=[(n,l,J,t) for n in (257,513) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
COUNTS=np.array([c for c in itertools.product(range(2,11),repeat=4) if sum(c)==16],dtype=np.int64)
def seed(i,p,k):return 280000000+i*1000000+p*100000+k

def draw(n,m,s,extra=True):
 return (qmc.Sobol(1+2*n+int(extra),scramble=True,bits=30,seed=s).random_base2(int(np.log2(m)))*B).astype(np.int64)
def decode(n,u):
 o=np.arange(n)-n//2;order=np.argsort(np.abs(o)*2+(o>0));z=ndtri(np.clip(u[:,1:1+2*n]/B,1e-15,1-1e-15))/np.sqrt(2);x=np.empty((len(u),n));p=x.copy();x[:,order]=z[:,0::2];p[:,order]=z[:,1::2];x+=.2+1.3*np.exp(-o**2/2);p+=.1+.4*np.exp(-o**2/2);return x,p,u[:,0]/B

def proposal(u,f):
 c=np.asarray(f['counts']);k=f['coord'];bins=np.searchsorted(np.cumsum(c),u[:,-1]//(B//16),side='right');v=u.copy();v[:,k]=u[:,k]//4+bins*(B//4);return v,bins,4./c[bins]

def both(case,s,m):
 n,l,J,t=case;st=time.perf_counter();u=draw(n,m,s);x,p,v=decode(n,u);draw_s=time.perf_counter()-st;z4=[];ze=[];path_s=jet_s=0.
 for j in range(m):
  st=time.perf_counter();X,pf,h=E.path(x[j],p[j],t,E.DT,l,J);path_s+=time.perf_counter()-st;st=time.perf_counter();z,_=S.sweep(X,pf,h,t,l,J,True);jet_s+=time.perf_counter()-st;k=int(128*v[j]);off=min(k,127-k);z4.append(z[(off+16*np.arange(4))%64].mean(0));ze.append(z.mean(0))
 return dict(seed=s,bins=(u[:,1:7]//(B//4)).tolist(),p4=np.asarray(z4).tolist(),exact=np.asarray(ze).tolist(),draw=draw_s,path=path_s,sweep=jet_s)

def fit(rows):
 b=np.concatenate([np.asarray(r['bins']) for r in rows]);out={}
 for a in ('p4','exact'):
  y=np.concatenate([np.asarray(r[a])[:,4] for r in rows]);scores=[];best=None
  for k in range(6):
   z=np.array([np.mean(y[b[:,k]==j]**2) for j in range(4)]);loss=(1/COUNTS)@z;idx=int(np.argmin(loss));c=COUNTS[idx];score=float(loss[idx]);scores.append(dict(second=z.tolist(),counts=c.tolist(),ratio=float(np.mean(z)/score)));key=(score,k,tuple(c))
   if best is None or key<best[0]:best=(key,dict(coord=k+1,counts=c.tolist(),pilot_ratio=float(np.mean(z)/score)))
  out[a]=best[1];out[a]['scores']=scores
 return out

def audit_stats(rows,f):
 b=np.concatenate([np.asarray(r['bins']) for r in rows]);out={}
 for a in ('p4','exact'):
  y=np.concatenate([np.asarray(r[a])[:,4] for r in rows]);q=f[a];w=4/np.asarray(q['counts'])[b[:,q['coord']-1]];out[a]=dict(ratio=float(np.mean(y*y)/np.mean(w*y*y)),max=float(np.abs(y).max()),moment=float(np.mean(y*y)))
 return out

def pilot(case,i):
 st=time.perf_counter();rows=[both(case,seed(i,1,j),32) for j in range(8)];f=fit(rows);elapsed=time.perf_counter()-st;a=[both(case,seed(i,2,j),32) for j in range(4)];return dict(rows=rows,fit=f,t=elapsed,audit=a,audit_stats=audit_stats(a,f))

def component(case,m,s,kind,raw=False):
 st=time.perf_counter();v,f,g=E.evaluate(case,m,s,7,kind);t=time.perf_counter()-st;r=dict(seed=s,m=m,k=kind,t=t,y=v.mean(0).tolist(),tail=float(np.abs(v).max()))
 if raw:r.update(v=v.tolist(),f=f.tolist(),g=g.tolist())
 return r

def loc(case,a,m,s,f,raw=False):
 n,l,J,t=case;st=time.perf_counter();u=draw(n,m,s,a!='std');weights=np.ones(m);bins=None;mode=a.removeprefix('w') if a!='std' else a
 if a in CANDS:u,bins,weights=proposal(u,f[mode])
 x,p,v=decode(n,u);z=S.batch(x,p,v,t,l,J,1 if a=='std' else 4 if mode=='p4' else 64,2 if mode=='exact' else 0);w=z*weights[:,None];elapsed=time.perf_counter()-st;r=dict(seed=s,m=m,arm=a,t=elapsed,y=w.mean(0).tolist(),raw_tail=float(np.abs(z[:,4]).max()),tail=float(np.abs(w[:,4]).max()))
 if raw:r.update(v=z.tolist(),w=w.tolist(),weights=weights.tolist(),bins=None if bins is None else bins.tolist())
 return r

def fullpanel(case,m,k,s):
 r=[component(case,m,s+j,1) for j in range(k)];return dict(parts=r,y=np.mean([z['y'] for z in r],0).tolist(),t=sum(z['t'] for z in r))
def localpanel(case,a,m,s,f,raw=False,res=None):
 g=loc(case,a,m,s,f,raw);d=res if res is not None else component(case,2,s+8,2,raw);return dict(g=g,d=d,y=(np.asarray(g['y'])+d['y']).tolist(),t=g['t']+d['t'])
def tasks():return [('full',m) for m in SIZES]+[(a,m) for a in ARMS[2:] for m in ((128,) if a=='std' else LS)]

def choose(rows,pt):
 med=lambda a,m:float(np.median([r['t'] for r in rows[a] if (r['parts'][0]['m'] if a=='full' else r['g']['m'])==m]));target=med('std',128);q={};fc=sum(r['t'] for r in rows['full']);q['std']=dict(m=128,k=1,pred=target,fit=sum(r['t'] for r in rows['std']))
 for a,b in PAIR:
  m=min(LS,key=lambda m:(abs((med(a,m)+med(b,m))/2-target),-m))
  for name in (a,b):q[name]=dict(m=m,k=1,pred=med(name,m),fit=sum(r['t'] for r in rows[name])+(pt if name in CANDS else 0))
 for a in BASE:
  opts=[(m,1) for m in SIZES] if a=='single' else list(itertools.product((4,8,16,32),range(2,9)));m,k=min(opts,key=lambda z:(abs(z[1]*med('full',z[0])-target),-z[0]*z[1],z[1],z[0]));q[a]=dict(m=m,k=k,pred=k*med('full',m),fit=fc)
 budget=max(N*z['pred']+z['fit'] for z in q.values());n=lambda pred,fit:max(N,min(64,round((budget-fit)/pred)))
 for a in BASE+('std',):q[a]['n']=n(q[a]['pred'],q[a]['fit'])
 for a,b in PAIR:q[a]['n']=q[b]['n']=n((q[a]['pred']+q[b]['pred'])/2,(q[a]['fit']+q[b]['fit'])/2)
 return q

def calibrate(case,i,p):
 rows={a:[] for a,_ in tasks()};ts=tasks();j=0
 for h in range(3):
  rot=h*7
  for a,m in ts[rot:]+ts[:rot]:
   s=seed(i,3,j*16);rows[a].append(fullpanel(case,m,1,s) if a=='full' else localpanel(case,a,m,s,p['fit']));j+=1
 st=time.perf_counter();q=choose(rows,p['t']);opt=time.perf_counter()-st
 for z in q.values():z['fit']+=opt
 return dict(rows=rows,q=q,opt=opt)

def cohort(case,i,h,q,f):
 rows={a:[] for a in ARMS}
 for j in range(max(z['n'] for z in q.values())):
  rot=(h+j)%len(GROUPS)
  for a in GROUPS[rot:]+GROUPS[:rot]:
   z=q[a];s=seed(i,4+h,j*128+16*GROUPS.index(a))
   if j>=z['n']:continue
   if a in BASE:rows[a].append(fullpanel(case,z['m'],z['k'],s));continue
   if a=='std':rows[a].append(localpanel(case,a,z['m'],s,f,True));continue
   b='w'+a;order=(a,b) if (h+j)%2==0 else (b,a);d=component(case,2,s+8,2,True)
   for name in order:rows[name].append(localpanel(case,name,z['m'],s,f,True,d))
 return dict(rows=rows,summary=stats(rows,q))

def comps(a):return BASE+('std',a[1:])
def stats(rows,q):
 out={}
 for a in ARMS:
  y=np.asarray([r['y'] for r in rows[a]]);v=y.var(0,ddof=1)/len(y);out[a]=dict(mean=y.mean(0).tolist(),var=v.tolist(),cost=sum(r['t'] for r in rows[a])+q[a]['fit'])
 out['vs']={}
 for a in CANDS:
  v=np.asarray(out[a]['var']);out['vs'][a]={}
  for b in comps(a):
   u=np.asarray(out[b]['var']);c=out[b]['cost']/out[a]['cost'];out['vs'][a][b]=dict(eff=float(u.max()/v.max()*c),cubic=float(u[4]/v[4]*c),trace=float(u.sum()/v.sum()*c),cost=c)
 return out

def bootstrap(co,q,s):
 rng=np.random.default_rng(s);vs={a:[] for a in ARMS};ts={a:[] for a in ARMS};pv={a:[] for a in ARMS};pt={a:[] for a in ARMS}
 for h in co:
  ix={a:rng.integers(0,q[a]['n'],size=(BOOT,q[a]['n'])) for a in GROUPS}
  for a in ARMS:
   y=np.asarray([r['y'] for r in h['rows'][a]]);t=np.asarray([r['t'] for r in h['rows'][a]]);n=len(y);j=ix[a[1:] if a in CANDS else a];vs[a].append(y[j].var(1,ddof=1)/n);ts[a].append(t[j].sum(1)+q[a]['fit']);pv[a].append(y.var(0,ddof=1)/n);pt[a].append(t.sum()+q[a]['fit'])
 v={a:np.mean(vs[a],0).max(1) for a in ARMS};t={a:np.sum(ts[a],0) for a in ARMS};p={a:np.mean(pv[a],0).max()*sum(pt[a]) for a in ARMS}
 return {a:{b:dict(eff=float(p[b]/p[a]),ci=np.quantile(v[b]/np.maximum(v[a],1e-300)*t[b]/t[a],[.025,.975]).tolist()) for b in comps(a)} for a in CANDS}
def gate(c):return {a:bool(all(all(v['eff']>=(2 if b in BASE else 1.25) and .8<=v['cost']<=1.25 for b,v in h['summary']['vs'][a].items()) for h in c['co']) and all(v['ci'][0]>1 for v in c['boot'][a].values())) for a in CANDS}
def dump(p,r):
 p.parent.mkdir(exist_ok=True,parents=True);tmp=p.with_suffix('.tmp')
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(r,separators=(',',':'),allow_nan=False)+'\n').encode())
 tmp.replace(p)
def load(p):return json.load(gzip.open(p,'rt'))
def work(i,cpu):
 if cpu is not None:os.sched_setaffinity(0,{cpu})
 st=time.perf_counter();case=CASES[i];p=pilot(case,i);dump(ROOT/'receipts'/f'pilot{i}.json.gz',p);print('pilot',i,{a:(v['coord'],v['counts'],v['pilot_ratio']) for a,v in p['fit'].items()},p['audit_stats'],flush=True);cal=calibrate(case,i,p);q=cal['q'];print('fit',i,{a:(z['m'],z['k'],z['n']) for a,z in q.items()},flush=True);co=[]
 for h in range(2):
  co.append(cohort(case,i,h,q,p['fit']));print('cohort',i,h,{a:{b:round(v['eff'],3) for b,v in co[-1]['summary']['vs'][a].items()} for a in CANDS},flush=True)
 c=dict(i=i,case=case,pilot=p,cal=cal,co=co,boot=bootstrap(co,q,seed(i,6,0)),elapsed=time.perf_counter()-st,cpu=cpu);c['gate']=gate(c);dump(ROOT/'receipts'/f'case{i}.json.gz',c);print('done',i,c['gate'],c['elapsed'],flush=True)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--cases',type=int,nargs='+',default=list(range(4)));ap.add_argument('--serial',action='store_true');a=ap.parse_args();assert len(set(a.cases))==len(a.cases) and all(0<=i<4 for i in a.cases);st=time.perf_counter();case=CASES[0];n,l,J,t=case;x,p,u=E.draw(n,2,seed(0,0,0))
 for P,mode in ((1,0),(4,0),(64,2)):S.batch(x,p,u,t,l,J,P,mode)
 for k in (1,2):E.evaluate(case,2,seed(0,0,k),7,k)
 warm=time.perf_counter()-st;cpus=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else []
 if a.serial or len(cpus)<len(a.cases):
  for i in a.cases:work(i,None)
 else:
  ps=[mp.Process(target=work,args=(i,cpu)) for i,cpu in zip(sorted(a.cases,reverse=True),cpus)]
  for p in ps:p.start()
  for p in ps:p.join();assert p.exitcode==0,p.exitcode
 cs=[load(ROOT/'receipts'/f'case{i}.json.gz') for i in sorted(a.cases)];complete=set(a.cases)==set(range(4));dump(ROOT/'receipts/run.json.gz',dict(parent=PARENT,pins=S.PINS,obs=E.OBS,warm=warm,elapsed=time.perf_counter()-st,complete=complete,cases=cs,gate={a:complete and all(c['gate'][a] for c in cs) for a in CANDS},python=sys.version,numpy=np.__version__,platform=platform.platform()));print('complete',complete,'elapsed',time.perf_counter()-st,flush=True)
if __name__=='__main__':main()
