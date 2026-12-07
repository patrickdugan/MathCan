"""IX-QFT-20: asymmetric spatial correction using pinned IX-QFT-19 kernel."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import sys,time,json,gzip,hashlib,resource,platform,math,importlib.util
import numpy as np
ROOT=Path(__file__).resolve().parent
PARENT='011cb0374bad612fdc63382e1c29fa8206b01a64'
PINS={'IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1'}
for name,sha in PINS.items():
 b=(ROOT.parent/name).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha,name
spec=importlib.util.spec_from_file_location('ix19',ROOT.parent/'IX-QFT-19/run.py');E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
CASES=E.CASES;OBS=E.OBS;REPS=12;TARGET=.09;FIT=3;AUDITS=4;AM=128
RS=(2,4,8,16);WIDTHS=(5,7);BASES=('single','block');CVS=tuple(f'w{w}r{r}' for w in WIDTHS for r in RS);ARMS=BASES+CVS

def seed(case,phase,number):return 40000000+case*10000000+phase*1000000+number

def measure(case,m,s,w,kind,raw=False):
 st=time.perf_counter();v,f,g=E.evaluate(case,m,s,w,kind);assert np.isfinite(v).all();row=dict(seed=s,m=m,y=v.mean(0).tolist(),max_abs=np.abs(v).max(0).tolist(),s=time.perf_counter()-st)
 if raw:row.update(v=v.tolist(),full=f.tolist(),local=g.tolist())
 return row

def costline(rows):
 a,b=(float(np.median([x['s'] for x in rows if x['m']==m])) for m in (32,128));slope=max(1e-8,(b-a)/96);return max(0.,a-32*slope),slope

def choose(rows,opt=0.):
 cal={};full=rows['full'];intercept,slope=costline(full);fs=sum(x['s'] for x in full)+opt
 def pick(counts,predict):return min(counts,key=lambda m:(abs(predict(m)-TARGET),m))
 powers=[2**k for k in range(3,12)]
 for a in BASES:
  if a=='single':m=pick(powers,lambda m:intercept+slope*m+fs/REPS);pred=intercept+slope*m+fs/REPS
  else:
   c=float(np.median([x['s'] for x in full if x['m']==32]));m=32*pick(range(1,129),lambda k:k*c+fs/REPS);pred=m/32*c+fs/REPS
  cal[a]=dict(m=m,r=0,fit_s=fs,pred_s=pred)
 for w in WIDTHS:
  g=rows[f'g{w}'];intercept,slope=costline(g);fs=sum(x['s'] for x in g)+sum(x['s'] for r in RS for x in rows[f'r{w}_{r}'])+opt
  for r in RS:
   cr=float(np.median([x['s'] for x in rows[f'r{w}_{r}']]));m=pick(powers,lambda m:intercept+slope*m+cr+fs/REPS);cal[f'w{w}r{r}']=dict(m=m,r=r,fit_s=fs,pred_s=intercept+slope*m+cr+fs/REPS)
 return cal

def fit(case,i):
 rows={};serial=0
 for name,w,kind,sizes in [('full',case[0],1,(32,128))]+[(f'g{w}',w,0,(32,128)) for w in WIDTHS]+[(f'r{w}_{r}',w,2,(r,)) for w in WIDTHS for r in RS]:
  rows[name]=[]
  for m in sizes:
   for _ in range(FIT):rows[name].append(measure(case,m,seed(i,1,serial),w,kind));serial+=1
 st=time.perf_counter();choose(rows);opt=time.perf_counter()-st
 return dict(rows=rows,opt_s=opt,allocation=choose(rows,opt))

def panel(case,a,q,s):
 st=time.perf_counter();m=q['m'];r=q['r'];res=None
 if a=='block':blocks=[measure(case,32,s+k,case[0],1) for k in range(m//32)]
 elif a=='single':blocks=[measure(case,m,s,case[0],1)]
 else:
  w=int(a[1]);blocks=[measure(case,m,s,w,0)];res=measure(case,r,s+256,w,2)
 g=np.mean([b['y'] for b in blocks],axis=0);d=np.array(res['y']) if res is not None else np.zeros(7)
 return dict(blocks=blocks,residual=res,y=(g+d).tolist(),s=time.perf_counter()-st)

def audit(case,i):
 rows=[]
 for k in range(AUDITS):
  s=seed(i,2,k);rows.append(dict(w5=measure(case,AM,s,5,2,True),w7=measure(case,AM,s,7,2,True)))
 return rows

def audit_summary(rows):
 f=np.concatenate([r['w5']['full'] for r in rows]);mu=np.array([np.mean(r['w5']['full'],0) for r in rows]);out=dict(mean=mu.mean(0).tolist(),se=(mu.std(0,ddof=1)/np.sqrt(len(mu))).tolist(),widths={})
 for w in WIDTHS:
  d=np.concatenate([r[f'w{w}']['v'] for r in rows]);a=np.abs(d);top=np.sort(a,axis=0)[-math.ceil(.01*len(a)):].sum(0);out['widths'][str(w)]=dict(trace_fraction=float(d.var(0,ddof=1).sum()/f.var(0,ddof=1).sum()),max_abs=float(a.max()),top_fraction=np.divide(top,a.sum(0),out=np.zeros(7),where=a.sum(0)>0).tolist(),mean=d.mean(0).tolist())
 return out

def summary(rows,cal,ref):
 out={};mu=np.asarray(ref['mean'])
 for a in ARMS:
  ps=[r[a] for r in rows];y=np.array([p['y'] for p in ps]);v=y.var(0,ddof=1);mse=np.mean((y-mu)**2,0);s=sum(p['s'] for p in ps);tot=s+cal[a]['fit_s'];out[a]=dict(mean=y.mean(0).tolist(),var=v.tolist(),mse=mse.tolist(),max_var=float(v.max()),trace_var=float(v.sum()),max_mse=float(mse.max()),sum_s=s,total_s=tot)
 for a in CVS:
  q=out[a];q['vs']={}
  for b in BASES:
   z=out[b];cr=z['total_s']/q['total_s'];q['vs'][b]=dict(cost_ratio=cr,eff=z['max_var']/q['max_var']*cr,trace_eff=z['trace_var']/q['trace_var']*cr,reference_eff=z['max_mse']/q['max_mse']*cr,inference_eff=z['max_var']/q['max_var']*z['sum_s']/q['sum_s'])
 return out

def gates(cases):
 result={}
 for a in CVS:
  v=[[h['summary'][a]['vs'][b]['eff'] for h in c['cohorts'] for b in BASES] for c in cases];p=min(min(x) for x in v[:4]);s=min(v[4]);costs=[h['summary'][a]['vs']['single']['cost_ratio'] for c in cases for h in c['cohorts']];match=all(2/3<=c<=1.5 for c in costs);result[a]=dict(primary_min=p,scale_min=s,cost_min=min(costs),cost_max=max(costs),matched=match,advance=bool(p>=2 and s>=1 and match))
 return result

def main():
 E.check_pins();st=time.perf_counter()
 for k in range(3):measure(CASES[0],2,seed(0,0,k),5,k)
 warm=time.perf_counter()-st;cases=[]
 for i,case in enumerate(CASES):
  f=fit(case,i);cal=f['allocation'];print('fit',i,[(a,q['m'],q['r'],round(q['pred_s'],4)) for a,q in cal.items()],flush=True)
  auditrows=audit(case,i);ref=audit_summary(auditrows);print('audit',i,ref['widths'],flush=True);cohorts=[]
  for h in range(2):
   rows=[]
   for j in range(REPS):
    rotate=(h+j)%len(ARMS);order=ARMS[rotate:]+ARMS[:rotate];row={}
    for a in order:row[a]=panel(case,a,cal[a],seed(i,3+h,j*10000+ARMS.index(a)*512))
    rows.append(row)
   sm=summary(rows,cal,ref);cohorts.append(dict(rows=rows,summary=sm));print('cohort',i,h,[(a,round(sm[a]['vs']['single']['eff'],3),round(sm[a]['vs']['single']['cost_ratio'],3)) for a in CVS],flush=True)
  cases.append(dict(case=case,fit=f,audit=auditrows,reference=ref,cohorts=cohorts));rec=dict(parent=PARENT,pins=PINS,obs=OBS,config=dict(target=TARGET,reps=REPS,fit=FIT,audits=AUDITS,audit_roots=AM,arms=ARMS),cases=cases,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,python=sys.version,platform=platform.platform(),numpy=np.__version__)
  if len(cases)==len(CASES):rec['gate']=gates(cases)
  tmp=ROOT/'receipts/run.tmp.gz'
  with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write((json.dumps(rec,allow_nan=False,separators=(',',':'))+'\n').encode())
  tmp.replace(ROOT/'receipts/run.json.gz')
 print('gate',rec['gate'],'elapsed',rec['elapsed_s'],flush=True)
if __name__=='__main__':main()
