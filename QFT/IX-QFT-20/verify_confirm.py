"""Replay confirmation with independent cost/variance arithmetic and seed checks."""
import confirm as C
import run as R
import hashlib,gzip,json,subprocess,numpy as np
from pathlib import Path
P=Path(__file__).resolve().parent
checks=0
def ck(x):
 global checks
 assert bool(x),f'check {checks+1}'
 checks+=1
def near(a,b):ck(np.allclose(a,b,rtol=2e-11,atol=1e-14))
ck(subprocess.run(['sha256sum','-c','confirm.sha256'],cwd=P,capture_output=True).returncode==0)
ck((P/'receipts/confirm.exit').read_text().strip()=='0')
source=P/'receipts/run.json.gz';d=json.load(gzip.open(source,'rt'));q=json.load(gzip.open(P/'receipts/confirm.json.gz','rt'))
ck(q['source_sha256']==hashlib.sha256(source.read_bytes()).hexdigest());ck(q['case']==d['cases'][4]['case']);ck(q['arms']==list(C.ARMS));ck(q['reps']==24);ck(len(q['cohorts'])==2)
cal=q['allocation'];ck(cal=={a:d['cases'][4]['fit']['allocation'][a] for a in C.ARMS});seeds=set();old=set()
def collect(o):
 if isinstance(o,dict):
  if 'seed' in o:old.add(o['seed'])
  for v in o.values():collect(v)
 elif isinstance(o,list):
  for v in o:collect(v)
collect(d)
roots=0;resroots=0
for h,co in enumerate(q['cohorts']):
 ck(len(co['rows'])==24)
 for j,row in enumerate(co['rows']):
  ck(set(row)==set(C.ARMS))
  for a,p in row.items():
   s=R.seed(4,8+h,j*10000+C.ARMS.index(a)*512);m=cal[a]['m'];r=cal[a]['r'];ck(sum(b['m'] for b in p['blocks'])==m);ck(len(p['blocks'])==(m//32 if a=='block' else 1));roots+=m
   for k,b in enumerate(p['blocks']):ck(b['seed']==s+k);ck(b['seed'] not in seeds|old);seeds.add(b['seed']);ck(b['s']>0)
   g=np.mean([b['y'] for b in p['blocks']],axis=0)
   if r:
    b=p['residual'];ck(b['seed']==s+256);ck(b['seed'] not in seeds|old);seeds.add(b['seed']);ck(b['m']==r);ck(b['s']>0);near(p['y'],g+np.array(b['y']));resroots+=r
   else:ck(p['residual'] is None);near(p['y'],g)
   ck(np.isfinite(p['y']).all());ck(p['s']>0)
 for a in C.ARMS:
  vals=np.asarray([row[a]['y'] for row in co['rows']]);v=vals.var(0,ddof=1);cost=sum(row[a]['s'] for row in co['rows'])+cal[a]['fit_s'];z=co['summary'][a];near(v.max(),z['max_var']);near(v.sum(),z['trace_var']);near(cost,z['cost']);near(vals.mean(0),z['mean'])
  if a not in C.ARMS[:2]:
   for b in C.ARMS[:2]:
    bvar=np.asarray([row[b]['y'] for row in co['rows']]).var(0,ddof=1);bc=sum(row[b]['s'] for row in co['rows'])+cal[b]['fit_s'];z=co['summary'][a]['vs'][b];near(bc/cost,z['cost_ratio']);near(bvar.max()/v.max()*bc/cost,z['eff']);near(bvar.sum()/v.sum()*bc/cost,z['trace_eff'])
rec=dict(checks=checks,panels=192,unique_seeds=len(seeds),cheap_or_baseline_roots=roots,residual_roots=resroots,test_insertion_evaluations=2*roots+4*resroots,elapsed_s=q['elapsed_s']);(P/'receipts/verify_confirm.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec,indent=2))
