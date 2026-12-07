"""Replay the frozen pilot and independently check paired-response identities."""
import run as R
import numpy as np, gzip,json,csv,subprocess,math,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
checks=0;seeds=set()
def ck(x):
 global checks
 assert bool(x),f'check {checks+1}'
 checks+=1
def near(a,b):ck(np.shape(a)==np.shape(b) and np.allclose(a,b,rtol=2e-11,atol=1e-14))
def compare(a,b):
 if isinstance(a,dict):
  ck(a.keys()==b.keys())
  for k in a:compare(a[k],b[k])
 elif isinstance(a,(str,int,bool)):ck(a==b)
 else:near(a,b)
def register(row,duplicate=False):
 s=row['seed'];ck(s not in seeds if not duplicate else s in seeds)
 seeds.add(s);ck(row['s']>0);ck(row['m']>0 and row['m']&(row['m']-1)==0);ck(np.isfinite(row['y']).all());ck(np.isfinite(row['max_abs']).all());ck((np.abs(row['y'])<=np.array(row['max_abs'])+1e-14).all())
def auditrow(row,duplicate=False):
 register(row,duplicate);v,f,g=map(np.array,(row['v'],row['full'],row['local']));ck(v.shape==(R.AM,7));ck(np.isfinite(v).all());near(v,f-g);near(v.mean(0),row['y']);near(np.abs(v).max(0),row['max_abs']);return f

def verify():
 st=time.perf_counter();R.E.check_pins();ck((ROOT/'receipts/exit').read_text().strip()=='0');ck(subprocess.run(['sha256sum','-c','frozen.sha256'],cwd=ROOT,capture_output=True).returncode==0)
 d=json.load(gzip.open(ROOT/'receipts/run.json.gz','rt'));ck(d['parent']==R.PARENT);compare(d['pins'],R.PINS);ck(len(d['cases'])==5);ck(d['config']['arms']==list(R.ARMS));out=[];testroots=0;resroots=0;testpanels=0;max_res=0.;max_kernel=0.
 for i,c in enumerate(d['cases']):
  case=tuple(c['case']);ck(case==R.CASES[i]);cal=c['fit']['allocation'];fr=c['fit']['rows'];serial=0
  for name,rows in fr.items():
   ck(len(rows)==(6 if name in ('full','g5','g7') else 3))
   for b in rows:register(b);ck(b['seed']==R.seed(i,1,serial));serial+=1
  compare(cal,R.choose(fr,c['fit']['opt_s']))
  for a,q in cal.items():
   ck(q['m']>=8);ck(q['fit_s']>0);ck(q['r']==(int(a[3:]) if a in R.CVS else 0));ck(q['m']%32==0 if a=='block' else q['m']&(q['m']-1)==0)
  for k,p in enumerate(c['audit']):
   ck(p['w5']['seed']==R.seed(i,2,k));ck(p['w5']['seed']==p['w7']['seed']);f=auditrow(p['w5']);near(f,auditrow(p['w7'],True));max_res=max(max_res,max(p['w5']['max_abs']),max(p['w7']['max_abs']))
  compare(c['reference'],R.audit_summary(c['audit']));ck(len(c['cohorts'])==2)
  for h,co in enumerate(c['cohorts']):
   ck(len(co['rows'])==R.REPS)
   for j,row in enumerate(co['rows']):
    ck(set(row)==set(R.ARMS))
    for a,p in row.items():
     q=cal[a];testpanels+=1;s=R.seed(i,3+h,j*10000+R.ARMS.index(a)*512);ck(p['s']>0);ck(sum(b['m'] for b in p['blocks'])==q['m']);ck(len(p['blocks'])==(q['m']//32 if a=='block' else 1));testroots+=q['m']
     for k,b in enumerate(p['blocks']):register(b);ck(b['seed']==s+k)
     g=np.mean([b['y'] for b in p['blocks']],0);r=p['residual']
     if a in R.CVS:register(r);ck(r['seed']==s+256);ck(r['m']==q['r']);resroots+=r['m'];near(p['y'],g+np.asarray(r['y']))
     else:ck(r is None);near(p['y'],g)
   compare(co['summary'],R.summary(co['rows'],cal,c['reference']))
   for a in R.CVS:
    z=co['summary'][a]
    for b in R.BASES:
     base=co['summary'][b];# independent arithmetic of the main metric
     vv=np.var([r[a]['y'] for r in co['rows']],axis=0,ddof=1);bv=np.var([r[b]['y'] for r in co['rows']],axis=0,ddof=1)
     eff=float(bv.max()/vv.max()*(sum(r[b]['s'] for r in co['rows'])+cal[b]['fit_s'])/(sum(r[a]['s'] for r in co['rows'])+cal[a]['fit_s']));near(eff,z['vs'][b]['eff']);out.append(dict(case=i,cohort=h,arm=a,baseline=b,g=cal[a]['m'],r=cal[a]['r'],eff=eff,cost_ratio=z['vs'][b]['cost_ratio'],trace_eff=z['vs'][b]['trace_eff'],reference_eff=z['vs'][b]['reference_eff']))
  # Independently evaluate pinned full and local kernels on fresh states.
  n,l,J,t=case;s=R.seed(i,6,0);x,p,u=R.E.draw(n,8,s);q=(2*np.minimum((R.E.K*u).astype(np.int64),R.E.K-1)+1)*(round(t/R.E.DT)//(2*R.E.K))
  for w in (5,7,n):
   v,f,g=R.E.calc(x,p,q,t,l,J,w,2);near(v,f-g)
   for a in range(8):
    X,pf,dt=R.E.path(x[a],p[a],t,R.E.DT,l,J);j=n//2;lo=j-w//2;hi=j+w//2+1;ans=np.zeros(7)
    for node in (q[a],len(X)-1-q[a]):
     for k in range(j-2,j+3):ans+=t*l/8*X[node,k]*R.E.jet(np.ascontiguousarray(X[node:,lo:hi]),np.ascontiguousarray(pf[lo:hi]),dt,l,J,k-lo,j-lo)
    near(ans,g[a]);max_kernel=max(max_kernel,float(np.max(np.abs(ans-g[a]))))
   if w==n:near(v,np.zeros_like(v))
  for lam,J0 in ((0.,J),(l,0.)):
   v,f,g=R.E.calc(x,p,q,t,lam,J0,5,2);near(v,np.zeros_like(v))
   if lam==0.:near(f,np.zeros_like(f));near(g,np.zeros_like(g))
 compare(d['gate'],R.gates(d['cases']));ck(testpanels==5*2*R.REPS*len(R.ARMS))
 with (ROOT/'receipts/summary.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
 receipt=dict(checks=checks,unique_component_seeds=len(seeds),testpanels=testpanels,cheap_or_baseline_roots=testroots,residual_roots=resroots,test_insertion_evaluations=2*testroots+4*resroots,audit_roots=5*R.AUDITS*R.AM,max_audit_residual=max_res,max_kernel_discrepancy=max_kernel,verify_s=time.perf_counter()-st)
 (ROOT/'receipts/verify.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__':verify()
