"""IX-QFT-25: expectation-preserving local sampling, frozen pilot rules."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import sys,time,hashlib,importlib.util,itertools,json,gzip,multiprocessing as mp,argparse,platform
from pathlib import Path
import numpy as np
from scipy.stats import qmc
from scipy.special import ndtri
ROOT=Path(__file__).resolve().parent
PARENT='ec978376fecca96051a1d00de1a2ffcbb09d2f7c'
PINS={'IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3'}
for p,h in PINS.items():
 b=(ROOT.parent/p).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h or (p.endswith('19/run.py') and hashlib.sha256(b).hexdigest()=='c8a01d10211467144c4b31ed23cfbc2b84fe25a46c1109738fd087d140736e95'),p
p=ROOT.parent/'IX-QFT-19/run.py';spec=importlib.util.spec_from_file_location('ix19',p);E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
B=2**30;N=32;BOOT=2000;SIZES=(4,8,16,32,64,128);BASE=('single','block');LOC=('std','anti','strat','cv');ARMS=BASE+LOC;CANDS=LOC[1:];CASES=[(n,l,J,t) for n in (257,513) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
def seed(i,p,k):return 250000000+i*1000000+p*100000+k

def uniform(n,m,s):return (qmc.Sobol(1+2*n,scramble=True,bits=30,seed=s).random_base2(int(np.log2(m)))*B).astype(np.int64)
def features(u):
 z=2*(u[:,1:7]+.5)/B-1;f=4*np.minimum((u[:,0]+.5)/B,1-(u[:,0]+.5)/B)-1
 return np.column_stack((z,z*z-(1-float(B)**-2)/3,z**3,f))
def evaluate(case,u,kind):
 n,l,J,t=case;m=len(u);o=np.arange(n)-n//2;order=np.argsort(np.abs(o)*2+(o>0));g=ndtri(np.clip(u[:,1:]/B,1e-15,1-1e-15))/np.sqrt(2);x=np.empty((m,n));p=x.copy();x[:,order]=g[:,0::2];p[:,order]=g[:,1::2];x+=.2+1.3*np.exp(-o**2/2);p+=.1+.4*np.exp(-o**2/2);idx=(2*(u[:,0]//(B//E.K))+1)*(round(t/E.DT)//(2*E.K));return E.calc(x,p,idx,t,l,J,7,kind)
def sample(case,m,s,kind,raw=False):
 st=time.perf_counter();u=uniform(case[0],m,s);v,f,g=evaluate(case,u,kind);r=dict(s=s,m=m,k=kind,t=time.perf_counter()-st,y=v.mean(0).tolist(),tail=float(np.abs(v).max()))
 if raw:r.update(v=v.tolist(),f=f.tolist(),g=g.tolist())
 return r

def pilot_fit(rows):
 u=np.concatenate([np.asarray(r['u']) for r in rows]);y=np.concatenate([np.asarray(r['v']) for r in rows]);X=features(u);beta=np.linalg.solve(X.T@X+.01*len(X)*np.eye(X.shape[1]),X.T@(y-y.mean(0)));scores=[]
 for j in range(1,7):
  g=np.where(u[:,j]<B//4,0,np.where(u[:,j]<3*B//4,1,2));means=np.array([y[g==k,4].mean() for k in range(3)]);w=np.array([.25,.5,.25]);scores.append(float(np.sum(w*(means-w@means)**2)))
 return dict(coord=int(np.argmax(scores))+1,scores=scores,beta=beta.tolist(),tail=float(np.abs(y[:,4]).max()))
def pilot(case,i):
 st=time.perf_counter();rows=[]
 for j in range(8):
  s=seed(i,1,j);u=uniform(case[0],128,s);v,_,_=evaluate(case,u,0);rows.append(dict(s=s,u=u[:,:7].tolist(),v=v.tolist()))
 fit=pilot_fit(rows);return dict(rows=rows,fit=fit,t=time.perf_counter()-st)
def local(case,a,s,fit):
 st=time.perf_counter();n=case[0];parts=[];raw=None
 if a in ('std','cv'):
  u=uniform(n,128,s);v,_,_=evaluate(case,u,0);raw=(u,v);parts=[s]
 elif a=='anti':
  u=uniform(n,64,s);z=u.copy();z[:,1:]=B-1-z[:,1:];v,_,_=evaluate(case,np.concatenate((u,z)),0);parts=[s]
 else:
  vs=[];c=fit['coord']
  for h in range(2):
   for j,(m,lo,div) in enumerate(((16,0,4),(32,B//4,2),(16,3*B//4,4))):
    k=s+3*h+j;u=uniform(n,m,k);u[:,0]=u[:,0]//4+h*(B//4);u[:,c]=u[:,c]//div+lo;v0,_,_=evaluate(case,u,0);vs.append(v0);parts.append(k)
  v=np.concatenate(vs)
 elapsed=time.perf_counter()-st;r=dict(seeds=parts,t=elapsed,v=v.tolist(),y=v.mean(0).tolist())
 if a=='cv':r=cv_local(r,raw,fit)
 return r,raw

def cv_local(r,raw,fit):
 st=time.perf_counter();u,v=raw;feat=features(u);d=feat@np.asarray(fit['beta']);vv=v-d;t=time.perf_counter()-st;return dict(seeds=r['seeds'],t=r['t']+t,v=vv.tolist(),y=vv.mean(0).tolist(),feature_mean=feat.mean(0).tolist(),feature_t=t)
def addres(case,g,s):
 d=sample(case,2,s,2,True);return dict(g=g,d=d,y=(np.asarray(g['y'])+d['y']).tolist(),t=g['t']+d['t'])
def singlelocal(case,a,s,fit):return addres(case,local(case,a,s,fit)[0],s+8)
def fullpanel(case,m,k,s):
 z=[sample(case,m,s+j,1) for j in range(k)];return dict(parts=z,y=np.mean([r['y'] for r in z],0).tolist(),t=sum(r['t'] for r in z))
def choose(cal,pilot_t):
 med=lambda x:float(np.median([r['t'] for r in x]))
 # Build full timings directly from the measured scalar durations.
 f={m:float(np.median([r['t'] for r in cal['full'] if r['m']==m])) for m in SIZES};fc=sum(r['t'] for r in cal['full']);q={a:dict(m=[128,2],n=N,pred=med(cal[a]),fit=sum(r['t'] for r in cal[a])+(pilot_t if a in ('strat','cv') else 0)) for a in LOC};target=float(np.median([N*r['pred']+r['fit'] for r in q.values()]))
 for a in BASE:
  opts=[(m,1) for m in SIZES] if a=='single' else list(itertools.product((4,8,16,32),range(2,9)))
  m,k,n=min(((m,k,n) for m,k in opts for n in range(N,65)),key=lambda z:(abs(fc+z[2]*z[1]*f[z[0]]-target),-z[0]*z[1],-z[2],z));q[a]=dict(m=[m,k],n=n,pred=k*f[m],fit=fc)
 return q

def calibrate(case,i,p):
 cal={a:[] for a in ('full',)+LOC};k=0
 for j in range(2):
  for m in SIZES:cal['full'].append(sample(case,m,seed(i,2,k),1));k+=20
  for a in LOC:cal[a].append(singlelocal(case,a,seed(i,2,k),p['fit']));k+=20
 st=time.perf_counter();q=choose(cal,p['t']);opt=time.perf_counter()-st
 for z in q.values():z['fit']+=opt
 return dict(rows=cal,q=q,opt=opt)
def cohort(case,i,h,q,fit):
 rows={a:[] for a in ARMS}
 for j in range(max(z['n'] for z in q.values())):
  s=seed(i,3+h,j*200);order=('single','block','std','anti','strat');rot=(j+h)%5
  for a in order[rot:]+order[:rot]:
   if j>=q[a]['n']:continue
   k=s+20*order.index(a)
   if a in BASE:rows[a].append(fullpanel(case,*q[a]['m'],k))
   elif a=='std':
    g,raw=local(case,a,k,fit);r=addres(case,g,k+8);rows[a].append(r);gc=cv_local(g,raw,fit);d=r['d'];rows['cv'].append(dict(g=gc,d=d,y=(np.asarray(gc['y'])+d['y']).tolist(),t=gc['t']+d['t']))
   else:rows[a].append(singlelocal(case,a,k,fit))
 return dict(rows=rows,summary=stats(rows,q))
def stats(rows,q):
 out={}
 for a in ARMS:
  z=rows[a];y=np.asarray([r['y'] for r in z]);v=y.var(0,ddof=1)/len(z);t=sum(r['t'] for r in z)+q[a]['fit'];out[a]=dict(var=v.tolist(),cost=t,mean=y.mean(0).tolist())
 out['vs']={}
 for a in CANDS:
  v=np.asarray(out[a]['var']);out['vs'][a]={}
  for b in BASE+('std',):
   u=np.asarray(out[b]['var']);c=out[b]['cost']/out[a]['cost'];out['vs'][a][b]=dict(eff=float(u.max()/v.max()*c),cubic=float(u[4]/v[4]*c),trace=float(u.sum()/v.sum()*c),cost=c)
 return out

def bootstrap(co,q,s):
 rng=np.random.default_rng(s);vv={a:[] for a in ARMS};tt={a:[] for a in ARMS}
 for h in co:
  ix0=rng.integers(0,N,size=(BOOT,N))
  for a in ARMS:
   z=h['rows'][a];y=np.asarray([r['y'] for r in z]);t=np.asarray([r['t'] for r in z]);n=len(z);ix=ix0 if a in ('std','cv') else rng.integers(0,n,size=(BOOT,n));vv[a].append(y[ix].var(1,ddof=1)/n);tt[a].append(t[ix].sum(1)+q[a]['fit'])
 v={a:np.mean(vv[a],0).max(1) for a in ARMS};t={a:np.sum(tt[a],0) for a in ARMS};return {a:{b:np.quantile(v[b]/np.maximum(v[a],1e-300)*t[b]/t[a],[.025,.975]).tolist() for b in BASE+('std',)} for a in CANDS}
def gates(c):return {a:bool(all(all(v['eff']>=(1.25 if b=='std' else 2) and (b=='std' or .8<=v['cost']<=1.25) for b,v in h['summary']['vs'][a].items()) for h in c['co']) and all(v[0]>1 for v in c['boot'][a].values())) for a in CANDS}
def dump(p,r):
 tmp=p.with_suffix('.tmp');p.parent.mkdir(exist_ok=True,parents=True)
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(r,separators=(',',':'),allow_nan=False)+'\n').encode())
 tmp.replace(p)
def work(i,cpu):
 if cpu is not None:os.sched_setaffinity(0,{cpu})
 st=time.perf_counter();case=CASES[i];p=pilot(case,i);print('pilot',i,p['fit']['coord'],p['fit']['scores'],p['fit']['tail'],flush=True);cal=calibrate(case,i,p);q=cal['q'];print('fit',i,{a:(v['m'],v['n']) for a,v in q.items()},flush=True);co=[]
 for h in range(2):
  co.append(cohort(case,i,h,q,p['fit']));print('cohort',i,h,{a:[round(v['eff'],3) for v in co[-1]['summary']['vs'][a].values()] for a in CANDS},flush=True)
 c=dict(i=i,case=case,pilot=p,cal=cal,co=co,boot=bootstrap(co,q,seed(i,5,0)),elapsed=time.perf_counter()-st,cpu=cpu);c['gate']=gates(c);dump(ROOT/'receipts'/f'case{i}.json.gz',c);print('done',i,c['gate'],c['elapsed'],flush=True)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--cases',type=int,nargs='+',default=list(range(4)));a=ap.parse_args();assert len(set(a.cases))==len(a.cases) and all(0<=i<4 for i in a.cases);st=time.perf_counter()
 for k in range(3):sample(CASES[0],2,seed(0,0,k),k)
 warm=time.perf_counter()-st;cpus=sorted(os.sched_getaffinity(0));ps=[mp.Process(target=work,args=(i,cpu)) for i,cpu in zip(sorted(a.cases,reverse=True),cpus)]
 for p in ps:p.start()
 for p in ps:p.join();assert p.exitcode==0,p.exitcode
 cs=[json.load(gzip.open(ROOT/'receipts'/f'case{i}.json.gz','rt')) for i in sorted(a.cases)];complete=set(a.cases)==set(range(4));dump(ROOT/'receipts/run.json.gz',dict(parent=PARENT,pins=PINS,obs=E.OBS,warm=warm,elapsed=time.perf_counter()-st,complete=complete,cases=cs,gate={a:complete and all(c['gate'][a] for c in cs) for a in CANDS},python=sys.version,numpy=np.__version__,platform=platform.platform()));print('complete',complete,'elapsed',time.perf_counter()-st,flush=True)
if __name__=='__main__':main()
