"""IX-QFT-26: conditional mirror integration, pinned IX-QFT-19 target."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import sys,time,hashlib,importlib.util,itertools,json,gzip,multiprocessing as mp,argparse,platform
from pathlib import Path
import numpy as np
from scipy.special import ndtri
ROOT=Path(__file__).resolve().parent
PARENT='c959409aba7286057bfa3d880d57415843a46464'
PINS={'IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3'}
for p,h in PINS.items():
 b=(ROOT.parent/p).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h or (p.endswith('19/run.py') and hashlib.sha256(b).hexdigest()=='c8a01d10211467144c4b31ed23cfbc2b84fe25a46c1109738fd087d140736e95'),p
p=ROOT.parent/'IX-QFT-19/run.py';spec=importlib.util.spec_from_file_location('ix19',p);E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
BASE=('single','block');LOC=('std','p2','p4','p8');ARMS=BASE+LOC;CANDS=LOC[1:];PAIR=dict(zip(LOC,(1,2,4,8)));SIZES=(4,8,16,32,64,128);LS=(16,32,64,128);N=48;BOOT=2000;AUDIT=128
CASES=[(n,l,J,t) for n in (257,513) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
def seed(i,phase,k):return 260000000+i*1000000+phase*100000+k
@E.njit(cache=True)
def multi(x,p,idx,t,l,J,P):
 n=x.shape[1];j=n//2;out=np.zeros((len(x),7));stride=round(t/E.DT)//256
 for r in range(len(x)):
  X,pf,h=E.path(x[r],p[r],t,E.DT,l,J);k=min(idx[r],127-idx[r])
  for a in range(P):out[r]+=E.paired(X,pf,h,t,l,J,j,j-3,j+4,(2*((k+a*(64//P))%64)+1)*stride)
 return out/P
def local_values(case,m,s,P):
 n,l,J,t=case;x,p,u=E.draw(n,m,s);idx=np.minimum((128*u).astype(np.int64),127);return multi(x,p,idx,t,l,J,P)
def iid(case,s):
 n,l,J,t=case;o=np.arange(n)-n//2;order=np.argsort(np.abs(o)*2+(o>0));u=np.random.default_rng(s).integers(0,2**30,size=(AUDIT,2*n),dtype=np.int64)/2**30;g=ndtri(np.clip(u,1e-15,1-1e-15))/np.sqrt(2);x=np.empty((AUDIT,n));p=x.copy();x[:,order]=g[:,0::2];p[:,order]=g[:,1::2];x+=.2+1.3*np.exp(-o**2/2);p+=.1+.4*np.exp(-o**2/2);return x,p
def audit_stats(v,s):
 v=np.asarray(v);mu=v.mean(1);between=mu.var(0,ddof=1);within=v.var(1).mean(0);total=between+within;var={};rng=np.random.default_rng(s);ix=rng.integers(0,len(v),size=(BOOT,len(v)));bb=mu[ix].var(1,ddof=1);ww=v.var(1)[ix].mean(1);z=ww/(bb+ww);tr=ww.sum(1)/(bb+ww).sum(1)
 for P in (1,2,4,8):
  q=sum(np.roll(v,-a*(64//P),axis=1) for a in range(P))/P;w=q.var(1).mean(0);var[str(P)]=dict(within=w.tolist(),remaining=(w/within).tolist(),total_relative=((between+w)/total).tolist(),mean_error=float(np.max(np.abs(q.mean(1)-mu))))
 ss=(mu[:,4]-mu[:,4].mean())**2
 return dict(between=between.tolist(),within=within.tolist(),fraction=(within/total).tolist(),trace_fraction=float(within.sum()/total.sum()),cubic_ci=np.quantile(z[:,4],[.025,.975]).tolist(),trace_ci=np.quantile(tr,[.025,.975]).tolist(),averages=var,max_cubic=float(np.abs(v[:,:,4]).max()),max_path_cubic=float(np.abs(mu[:,4]).max()),top_path_fraction=float(ss.max()/ss.sum()))
def audit(case,i):
 st=time.perf_counter();n,l,J,t=case;s=seed(i,1,0);x,p=iid(case,s);j=n//2;stride=round(t/E.DT)//256;v=np.empty((AUDIT,64,7));path_s=0.;jet_s=0.
 for r in range(AUDIT):
  t0=time.perf_counter();X,pf,h=E.path(x[r],p[r],t,E.DT,l,J);path_s+=time.perf_counter()-t0;t0=time.perf_counter()
  for a in range(64):v[r,a]=E.paired(X,pf,h,t,l,J,j,j-3,j+4,(2*a+1)*stride)
  jet_s+=time.perf_counter()-t0
 X,pf,h=E.path(x[0],p[0],t,E.DT,l,J);fold_error=max(float(np.abs(v[0,a]-E.paired(X,pf,h,t,l,J,j,j-3,j+4,(2*(127-a)+1)*stride)).max()) for a in range(64));idx=(2*np.arange(64)+1)*stride;ff,_,_=E.calc(np.repeat(x[:1],64,axis=0),np.repeat(p[:1],64,axis=0),idx,t,l,J,7,0);err=float(np.abs(ff-v[0]).max());assert max(err,fold_error)<1e-9
 return dict(seed=s,v=v.tolist(),summary=audit_stats(v,seed(i,1,1)),path_s=path_s,jet_s=jet_s,fold_error=fold_error,kernel_error=err,elapsed=time.perf_counter()-st)
def component(case,m,s,kind,P=1,raw=False):
 st=time.perf_counter()
 if kind==0:v=local_values(case,m,s,P)
 else:v,f,g=E.evaluate(case,m,s,7,kind)
 t=time.perf_counter()-st;assert np.isfinite(v).all();d=dict(seed=s,m=m,kind=kind,P=P,t=t,y=v.mean(0).tolist(),tail=float(np.abs(v).max()))
 if raw:
  if kind==0:d['cubic']=v[:,4].tolist()
  elif kind==2:d.update(v=v.tolist(),full=f.tolist(),local=g.tolist())
 return d
def panel(case,a,m,k,s,raw=False):
 if a in BASE:
  parts=[component(case,m,s+j,1) for j in range(k)];y=np.mean([r['y'] for r in parts],0)
 else:
  parts=[component(case,m,s,0,PAIR[a],raw),component(case,2,s+8,2,raw=raw)];y=np.sum([r['y'] for r in parts],0)
 return dict(parts=parts,y=y.tolist(),t=sum(r['t'] for r in parts))
def tasks():return [('full',m) for m in SIZES]+[(a,m) for a in LOC for m in ((128,) if a=='std' else LS)]
def choose(rows):
 med=lambda a,m:float(np.median([r['t'] for r in rows[a] if r['parts'][0]['m']==m]));target=med('std',128);q={};fc=sum(r['t'] for r in rows['full'])
 for a in LOC:
  m=min((128,) if a=='std' else LS,key=lambda m:(abs(med(a,m)-target),-m));q[a]=dict(m=m,k=1,pred=med(a,m),fit=sum(r['t'] for r in rows[a]))
 for a in BASE:
  opts=[(m,1) for m in SIZES] if a=='single' else list(itertools.product((4,8,16,32),range(2,9)));m,k=min(opts,key=lambda z:(abs(z[1]*med('full',z[0])-target),-z[0]*z[1],z));q[a]=dict(m=m,k=k,pred=k*med('full',m),fit=fc)
 budget=max(N*z['pred']+z['fit'] for z in q.values())
 for z in q.values():z['n']=max(N,min(96,round((budget-z['fit'])/z['pred'])))
 return dict(q=q,budget=budget,target=target)
def calibrate(case,i):
 rows={a:[] for a in ('full',)+LOC};ts=tasks();j=0
 for h in range(2):
  rot=h*7
  for a,m in ts[rot:]+ts[:rot]:rows[a].append(panel(case,'single' if a=='full' else a,m,1,seed(i,2,j*16)));j+=1
 st=time.perf_counter();alloc=choose(rows);opt=time.perf_counter()-st
 for z in alloc['q'].values():z['fit']+=opt
 return dict(rows=rows,alloc=alloc,opt=opt)
def cohort(case,i,h,q):
 rows={a:[] for a in ARMS}
 for j in range(max(z['n'] for z in q.values())):
  rot=(h+j)%len(ARMS)
  for a in ARMS[rot:]+ARMS[:rot]:
   z=q[a]
   if j<z['n']:rows[a].append(panel(case,a,z['m'],z['k'],seed(i,3+h,128*j+16*ARMS.index(a)),True))
 return dict(rows=rows,summary=stats(rows,q))
def stats(rows,q):
 out={}
 for a in ARMS:
  y=np.asarray([r['y'] for r in rows[a]]);v=y.var(0,ddof=1)/len(y);out[a]=dict(mean=y.mean(0).tolist(),var=v.tolist(),cost=sum(r['t'] for r in rows[a])+q[a]['fit'])
 out['vs']={}
 for a in CANDS:
  v=np.asarray(out[a]['var']);out['vs'][a]={}
  for b in BASE+('std',):
   u=np.asarray(out[b]['var']);c=out[b]['cost']/out[a]['cost'];out['vs'][a][b]=dict(eff=float(u.max()/v.max()*c),cubic=float(u[4]/v[4]*c),trace=float(u.sum()/v.sum()*c),cost=c)
 return out
def bootstrap(co,q,s):
 rng=np.random.default_rng(s);vs={a:[] for a in ARMS};ts={a:[] for a in ARMS};pv={a:[] for a in ARMS};pt={a:[] for a in ARMS}
 for h in co:
  for a in ARMS:
   y=np.asarray([r['y'] for r in h['rows'][a]]);t=np.asarray([r['t'] for r in h['rows'][a]]);n=len(y);ix=rng.integers(0,n,size=(BOOT,n));vs[a].append(y[ix].var(1,ddof=1)/n);ts[a].append(t[ix].sum(1)+q[a]['fit']);pv[a].append(y.var(0,ddof=1)/n);pt[a].append(t.sum()+q[a]['fit'])
 v={a:np.mean(vs[a],0).max(1) for a in ARMS};t={a:np.sum(ts[a],0) for a in ARMS};p={a:np.mean(pv[a],0).max()*sum(pt[a]) for a in ARMS}
 return {a:{b:dict(eff=float(p[b]/p[a]),ci=np.quantile(v[b]/np.maximum(v[a],1e-300)*t[b]/t[a],[.025,.975]).tolist()) for b in BASE+('std',)} for a in CANDS}
def gate(c):return {a:bool(all(all(v['eff']>=(1.25 if b=='std' else 2) and .8<=v['cost']<=1.25 for b,v in h['summary']['vs'][a].items()) for h in c['co']) and all(v['ci'][0]>1 for v in c['boot'][a].values())) for a in CANDS}
def dump(p,r):
 p.parent.mkdir(exist_ok=True,parents=True);tmp=p.with_suffix('.tmp')
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(r,separators=(',',':'),allow_nan=False)+'\n').encode())
 tmp.replace(p)
def work(i,cpu):
 if cpu is not None:os.sched_setaffinity(0,{cpu})
 st=time.perf_counter();case=CASES[i];a=audit(case,i);print('audit',i,a['summary']['fraction'][4],a['summary']['trace_fraction'],a['summary']['cubic_ci'],a['elapsed'],flush=True);cal=calibrate(case,i);q=cal['alloc']['q'];print('fit',i,{a:(v['m'],v['k'],v['n']) for a,v in q.items()},flush=True);co=[]
 for h in range(2):
  co.append(cohort(case,i,h,q));print('cohort',i,h,{a:[round(v['eff'],3) for v in co[-1]['summary']['vs'][a].values()] for a in CANDS},flush=True)
 c=dict(i=i,case=case,audit=a,cal=cal,co=co,boot=bootstrap(co,q,seed(i,5,0)),elapsed=time.perf_counter()-st,cpu=cpu);c['gate']=gate(c);dump(ROOT/'receipts'/f'case{i}.json.gz',c);print('done',i,c['gate'],c['elapsed'],flush=True)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--cases',type=int,nargs='+',default=list(range(4)));ap.add_argument('--serial',action='store_true');a=ap.parse_args();assert len(set(a.cases))==len(a.cases) and all(0<=i<4 for i in a.cases);st=time.perf_counter()
 for k in range(3):component(CASES[0],2,seed(0,0,k),k)
 for P in (2,4,8):component(CASES[0],2,seed(0,0,P+10),0,P)
 warm=time.perf_counter()-st;cpus=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else []
 if a.serial or len(cpus)<len(a.cases):
  for i in a.cases:work(i,None)
 else:
  ps=[mp.Process(target=work,args=(i,cpu)) for i,cpu in zip(sorted(a.cases,reverse=True),cpus)]
  for p in ps:p.start()
  for p in ps:p.join();assert p.exitcode==0,p.exitcode
 cs=[json.load(gzip.open(ROOT/'receipts'/f'case{i}.json.gz','rt')) for i in sorted(a.cases)];complete=set(a.cases)==set(range(4));dump(ROOT/'receipts/run.json.gz',dict(parent=PARENT,pins=PINS,obs=E.OBS,warm=warm,elapsed=time.perf_counter()-st,complete=complete,cases=cs,gate={a:complete and all(c['gate'][a] for c in cs) for a in CANDS},python=sys.version,numpy=np.__version__,platform=platform.platform()));print('complete',complete,'elapsed',time.perf_counter()-st,flush=True)
if __name__=='__main__':main()
