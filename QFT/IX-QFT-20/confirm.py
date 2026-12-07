"""Exploratory scaling confirmation; selected arms frozen after the main pilot."""
import run as R
import numpy as np, gzip,json,time,hashlib
from pathlib import Path
P=Path(__file__).resolve().parent
ARMS=('single','block','w5r4','w7r8'); REPS=24

def metrics(rows,cal):
 out={}
 for a in ARMS:
  vv=np.asarray([row[a]['y'] for row in rows]).var(axis=0,ddof=1); cost=sum(row[a]['s'] for row in rows)+cal[a]['fit_s'];out[a]=dict(max_var=float(vv.max()),trace_var=float(vv.sum()),cost=cost,mean=np.mean([row[a]['y'] for row in rows],axis=0).tolist())
 for a in ARMS[2:]:
  out[a]['vs']={b:dict(eff=out[b]['max_var']/out[a]['max_var']*out[b]['cost']/out[a]['cost'],cost_ratio=out[b]['cost']/out[a]['cost'],trace_eff=out[b]['trace_var']/out[a]['trace_var']*out[b]['cost']/out[a]['cost']) for b in ARMS[:2]}
 return out

def main():
 source=P/'receipts/run.json.gz';d=json.load(gzip.open(source,'rt'));c=d['cases'][4];case=tuple(c['case']);cal={a:c['fit']['allocation'][a] for a in ARMS};start=time.perf_counter()
 for k in range(3): R.measure(case,2,R.seed(4,7,k),5,k)
 warm=time.perf_counter()-start;cohorts=[]
 for h in range(2):
  rows=[]
  for j in range(REPS):
   k=(h+j)%len(ARMS);row={}
   for a in ARMS[k:]+ARMS[:k]: row[a]=R.panel(case,a,cal[a],R.seed(4,8+h,j*10000+ARMS.index(a)*512))
   rows.append(row)
  sm=metrics(rows,cal);cohorts.append(dict(rows=rows,summary=sm)); print('cohort',h,{a:sm[a]['vs'] for a in ARMS[2:]},flush=True)
 rec=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),case=case,arms=ARMS,reps=REPS,allocation=cal,cohorts=cohorts,warm_s=warm,elapsed_s=time.perf_counter()-start)
 with gzip.GzipFile(filename=str(P/'receipts/confirm.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(rec,allow_nan=False,separators=(',',':'))+'\n').encode())
 print('elapsed',rec['elapsed_s'])
if __name__=='__main__':main()
