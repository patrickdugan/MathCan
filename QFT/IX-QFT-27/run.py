"""IX-QFT-27: frozen kernel gate, then independent charged estimator comparisons."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,gzip,itertools,json,math,multiprocessing as mp,platform,resource,sys,time
from pathlib import Path
import numpy as np
import sweep as S
ROOT=S.ROOT;E=S.E;PARENT=S.PARENT
CASES=[(n,l,J,t) for n in (257,513) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
ENG=('f1','f4','f8','f64','dense','packed');BASE=('single','block');LOC=('std','p4','p8','exact');ARMS=BASE+LOC;COMP=BASE+('std','p4','p8');P={'std':1,'p4':4,'p8':8,'exact':64};SIZES=(4,8,16,32,64,128);LS=(16,32,64,128);N=32;BOOT=2000

def seed(i,phase,k):return 270000000+i*1000000+phase*100000+k

def dump(p,r):
 p.parent.mkdir(exist_ok=True,parents=True);tmp=p.with_suffix('.tmp')
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(r,separators=(',',':'),allow_nan=False)+'\n').encode())
 tmp.replace(p)
def load(p):return json.load(gzip.open(p,'rt'))
def discrepancy(v,ref):
 d=np.abs(v-ref);return dict(abs=float(d.max()),scaled=float((d/(1e-9+1e-10*np.abs(ref))).max()),count=d.size)
def kernel_summary(rows):
 out={}
 for a in ENG:
  ts=[r['times'][a]+r['path']+r['draw'] for r in rows];out[a]=dict(median=float(np.median(ts)),total=sum(ts),jet_median=float(np.median([r['times'][a] for r in rows])))
 for a in ('dense','packed'):
  out[a].update(errors={k:max(r['errors'][a][k]['scaled'] for r in rows) for k in ('response','coord')},max_abs={k:max(r['errors'][a][k]['abs'] for r in rows) for k in ('response','coord')});out[a]['speed64']=out['f64']['median']/out[a]['median'];out[a]['speed8']=out['f8']['median']/out[a]['median'];out[a]['pass']=max(out[a]['errors'].values())<=1 and out[a]['speed64']>1
 out['ref_coord_error']=max(r['coord_reference']['scaled'] for r in rows)
 return out

def stage_a(i):
 n,l,J,t=CASES[i];rows=[];start=time.perf_counter()
 for panel in range(8):
  s=seed(i,1,panel);st=time.perf_counter();x,p,u=E.draw(n,4,s);draw_s=(time.perf_counter()-st)/4
  for a in range(4):
   k=panel*4+a;offset=min(int(128*u[a]),127-int(128*u[a]));st=time.perf_counter();X,pf,h=E.path(x[a],p[a],t,E.DT,l,J);path_s=time.perf_counter()-st
   times={};v={};d={};rot=k%len(ENG)
   for eng in ENG[rot:]+ENG[:rot]:
    st=time.perf_counter()
    if eng in ('dense','packed'):v[eng],d[eng]=S.sweep(X,pf,h,t,l,J,eng=='packed')
    else:v[eng]=S.forward_pairs(X,pf,h,t,l,J,int(eng[1:]),offset)
    times[eng]=time.perf_counter()-st
   ref,der=S.forward_all(X,pf,h,t,l,J);ref_order=np.roll(ref,-offset,axis=0);e={z:dict(response=discrepancy(v[z],ref),coord=discrepancy(d[z],der)) for z in ('dense','packed')}
   # Inherited forward64 is in cyclic offset order, whereas sweep output is canonical.
   ref_err=discrepancy(v['f64'],ref_order);assert ref_err['scaled']<=1
   rows.append(dict(seed=s,root=a,offset=offset,draw=draw_s,path=path_s,times=times,errors=e,coord_reference=ref_err,forward=ref.tolist(),dense=v['dense'].tolist(),packed=v['packed'].tolist(),der_ref=der.tolist(),der_dense=d['dense'].tolist(),der_packed=d['packed'].tolist()))
 out=dict(i=i,case=CASES[i],rows=rows,summary=kernel_summary(rows),elapsed=time.perf_counter()-start,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
 dump(ROOT/'receipts'/f'a{i}.json.gz',out);print('A',i,{a:(round(out['summary'][a]['speed64'],3),round(out['summary'][a]['speed8'],3),out['summary'][a]['pass']) for a in ('dense','packed')},'elapsed',out['elapsed'],flush=True)
 return out

def select(a):
 if len(a)!=len(CASES):return None
 eligible=[z for z in ('dense','packed') if all(c['summary'][z]['pass'] for c in a)]
 return min(eligible,key=lambda z:(np.mean([np.log(c['summary'][z]['median']) for c in a]),z!='packed')) if eligible else None

def component(case,m,s,kind,pairs,mode,raw=False):
 n,l,J,t=case;st=time.perf_counter()
 if kind==0:
  x,p,u=E.draw(n,m,s);v=S.batch(x,p,u,t,l,J,pairs,mode)
 else:v,f,g=E.evaluate(case,m,s,7,kind)
 elapsed=time.perf_counter()-st;assert np.isfinite(v).all();d=dict(seed=s,m=m,kind=kind,P=pairs,mode=mode,t=elapsed,y=v.mean(0).tolist(),tail=float(np.abs(v).max()))
 if raw:
  if kind==0:d['v']=v.tolist()
  elif kind==2:d.update(v=v.tolist(),full=f.tolist(),local=g.tolist())
 return d

def panel(case,a,m,k,s,mode,raw=False):
 if a in BASE:
  parts=[component(case,m,s+j,1,1,0) for j in range(k)];y=np.mean([r['y'] for r in parts],0)
 else:
  parts=[component(case,m,s,0,P[a],mode if a=='exact' else 0,raw),component(case,2,s+8,2,1,0,raw)];y=np.sum([r['y'] for r in parts],0)
 return dict(parts=parts,y=y.tolist(),t=sum(r['t'] for r in parts))

def tasks():return [('full',m) for m in SIZES]+[(a,m) for a in LOC for m in ((128,) if a=='std' else LS)]
def choose(rows):
 med=lambda a,m:float(np.median([r['t'] for r in rows[a] if r['parts'][0]['m']==m]));target=med('std',128);q={};fc=sum(r['t'] for r in rows['full'])
 for a in LOC:
  m=min((128,) if a=='std' else LS,key=lambda m:(abs(med(a,m)-target),-m));q[a]=dict(m=m,k=1,pred=med(a,m),fit=sum(r['t'] for r in rows[a]))
 for a in BASE:
  opts=[(m,1) for m in SIZES] if a=='single' else list(itertools.product((4,8,16,32),range(2,9)));m,k=min(opts,key=lambda z:(abs(z[1]*med('full',z[0])-target),-z[0]*z[1],z[1],z[0]));q[a]=dict(m=m,k=k,pred=k*med('full',m),fit=fc)
 budget=max(N*z['pred']+z['fit'] for z in q.values())
 for z in q.values():z['n']=max(N,min(64,round((budget-z['fit'])/z['pred'])))
 return dict(q=q,budget=budget,target=target)

def calibrate(case,i,mode):
 rows={a:[] for a in ('full',)+LOC};ts=tasks();j=0
 for h in range(3):
  rot=h*7
  for a,m in ts[rot:]+ts[:rot]:rows[a].append(panel(case,'single' if a=='full' else a,m,1,seed(i,2,j*16),mode));j+=1
 st=time.perf_counter();alloc=choose(rows);opt=time.perf_counter()-st
 for z in alloc['q'].values():z['fit']+=opt
 return dict(rows=rows,alloc=alloc,opt=opt)

def stats(rows,q):
 out={}
 for a in ARMS:
  y=np.asarray([r['y'] for r in rows[a]]);v=y.var(0,ddof=1)/len(y);out[a]=dict(mean=y.mean(0).tolist(),var=v.tolist(),cost=sum(r['t'] for r in rows[a])+q[a]['fit'])
 v=np.asarray(out['exact']['var']);out['vs']={}
 for b in COMP:
  u=np.asarray(out[b]['var']);c=out[b]['cost']/out['exact']['cost'];out['vs'][b]=dict(eff=float(u.max()/v.max()*c),cubic=float(u[4]/v[4]*c),trace=float(u.sum()/v.sum()*c),cost=c)
 return out

def cohort(case,i,h,q,mode):
 rows={a:[] for a in ARMS}
 for j in range(max(z['n'] for z in q.values())):
  rot=(h+j)%len(ARMS)
  for a in ARMS[rot:]+ARMS[:rot]:
   z=q[a]
   if j<z['n']:rows[a].append(panel(case,a,z['m'],z['k'],seed(i,3+h,128*j+16*ARMS.index(a)),mode,True))
 return dict(rows=rows,summary=stats(rows,q))

def bootstrap(co,q,s):
 rng=np.random.default_rng(s);vs={a:[] for a in ARMS};ts={a:[] for a in ARMS};pv={a:[] for a in ARMS};pt={a:[] for a in ARMS}
 for h in co:
  for a in ARMS:
   y=np.asarray([r['y'] for r in h['rows'][a]]);t=np.asarray([r['t'] for r in h['rows'][a]]);n=len(y);ix=rng.integers(0,n,size=(BOOT,n));vs[a].append(y[ix].var(1,ddof=1)/n);ts[a].append(t[ix].sum(1)+q[a]['fit']);pv[a].append(y.var(0,ddof=1)/n);pt[a].append(t.sum()+q[a]['fit'])
 v={a:np.mean(vs[a],0).max(1) for a in ARMS};t={a:np.sum(ts[a],0) for a in ARMS};p={a:np.mean(pv[a],0).max()*sum(pt[a]) for a in ARMS}
 return {b:dict(eff=float(p[b]/p['exact']),ci=np.quantile(v[b]/np.maximum(v['exact'],1e-300)*t[b]/t['exact'],[.025,.975]).tolist()) for b in COMP}
def gate(c):
 return bool(all(all(v['eff']>=(1.25 if b=='std' else 2) and .8<=v['cost']<=1.25 for b,v in h['summary']['vs'].items() if b in BASE+('std',)) for h in c['co']) and all(c['boot'][b]['ci'][0]>1 for b in BASE+('std',)))

def stage_b(i,chosen):
 st=time.perf_counter();case=CASES[i];mode=2 if chosen=='packed' else 1;cal=calibrate(case,i,mode);q=cal['alloc']['q'];print('B fit',i,{a:(z['m'],z['k'],z['n']) for a,z in q.items()},flush=True);co=[]
 for h in range(2):
  co.append(cohort(case,i,h,q,mode));print('B cohort',i,h,{b:round(v['eff'],3) for b,v in co[-1]['summary']['vs'].items()},flush=True)
 c=dict(i=i,case=case,mode=mode,cal=cal,co=co,boot=bootstrap(co,q,seed(i,5,0)),elapsed=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss);c['gate']=gate(c);dump(ROOT/'receipts'/f'b{i}.json.gz',c);print('B done',i,c['gate'],c['elapsed'],flush=True)
 return c

def worker(phase,i,cpu,chosen):
 if cpu is not None:os.sched_setaffinity(0,{cpu})
 if phase=='a':stage_a(i)
 else:stage_b(i,chosen)
def parallel(phase,ids,chosen,serial):
 cpus=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else []
 if serial or len(cpus)<len(ids):
  for i in ids:worker(phase,i,None,chosen)
 else:
  ps=[mp.Process(target=worker,args=(phase,i,cpu,chosen)) for i,cpu in zip(sorted(ids,reverse=True),cpus)]
  for p in ps:p.start()
  for p in ps:p.join();assert p.exitcode==0,p.exitcode

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--stage',choices=['a','b','both'],default='both');ap.add_argument('--serial',action='store_true');args=ap.parse_args();st=time.perf_counter();case=CASES[0];n,l,J,t=case;x,p,u=E.draw(n,2,seed(0,0,0));X,pf,h=E.path(x[0],p[0],t,E.DT,l,J)
 for mode in (False,True):S.sweep(X,pf,h,t,l,J,mode)
 S.forward_all(X,pf,h,t,l,J)
 for m in (0,1,2):S.batch(x,p,u,t,l,J,4,m)
 for k in (1,2):E.evaluate(case,2,seed(0,0,k),7,k)
 warm=time.perf_counter()-st;ids=list(range(4))
 if args.stage in ('a','both'):parallel('a',ids,None,args.serial)
 a=[load(ROOT/'receipts'/f'a{i}.json.gz') for i in ids];chosen=select(a);print('A chosen',chosen,flush=True)
 summary=dict(parent=PARENT,pins=S.PINS,obs=E.OBS,python=sys.version,numpy=np.__version__,platform=platform.platform(),warm=warm,a=[dict(i=c['i'],case=c['case'],summary=c['summary'],elapsed=c['elapsed'],rss_kib=c['rss_kib']) for c in a],chosen=chosen,storage=dict(dense_tensor_bytes=2*14**3*8,packed_tensor_bytes=2*S.NT*8,gradient_hessian_bytes=2*(14+14**2)*8,lookup_bytes=S.LUT.nbytes),b=[],complete=False,global_gate=False)
 dump(ROOT/'receipts/summary.json.gz',summary)
 if chosen and args.stage in ('b','both'):
  parallel('b',ids,chosen,args.serial);b=[load(ROOT/'receipts'/f'b{i}.json.gz') for i in ids];summary.update(b=[dict(i=c['i'],case=c['case'],cal=c['cal']['alloc'],co=[h['summary'] for h in c['co']],boot=c['boot'],gate=c['gate'],elapsed=c['elapsed'],rss_kib=c['rss_kib']) for c in b],complete=True,global_gate=all(c['gate'] for c in b))
 elif not chosen:summary['complete']=True
 summary['elapsed']=time.perf_counter()-st;dump(ROOT/'receipts/summary.json.gz',summary);print('complete',summary['complete'],'global_gate',summary['global_gate'],'elapsed',summary['elapsed'],flush=True)
if __name__=='__main__':main()
