"""Portable timing ledger; regenerate numerical panel values from frozen seeds."""
import argparse,base64,gzip,hashlib,json,zlib
from pathlib import Path
import numpy as np
import run as R
FITKEYS=('full','w5r4','w7r8')+R.LEVELS

def pack(x):return base64.b64encode(zlib.compress(np.asarray(x,dtype='<f8').tobytes(),9)).decode()
def unpack(x):return np.frombuffer(zlib.decompress(base64.b64decode(x)),dtype='<f8')

def endpoints(c):
 return dict(eff=[[h['summary']['vs'][a]['eff'] for a in R.ARMS[:-1]] for h in c['cohorts']],cost=[[h['summary']['vs'][a]['cost_ratio'] for a in R.ARMS[:-1]] for h in c['cohorts']],bootstrap=c['bootstrap'],tails=c['tails'])

def make(raw):
 r=json.load(gzip.open(raw,'rt'));out=dict(parent=R.PARENT,raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest(),complete=r['complete'],advance=r['advance'],cases=[])
 for c in r['cases']:
  fit=c['fit'];times=[p['s'] for a in FITKEYS for p in fit['rows'][a]]+[fit['opt_s']]+[p['s'] for h in c['cohorts'] for a in R.ARMS for p in h['rows'][a]];out['cases'].append(dict(i=c['i'],q=fit['allocation']['q'],times=pack(times),diagnostic=c['diagnostic'],**endpoints(c)))
 return out

def replay(ledger,raw=None,ids=None):
 assert ledger['parent']==R.PARENT;arch={c['i']:c for c in raw['cases']} if raw else {};errors=[];rebuilt=[]
 def compare(a,b):
  if isinstance(a,dict):
   assert a.keys()==b.keys()
   for k in a:compare(a[k],b[k])
  else:
   assert np.allclose(a,b,rtol=1e-10,atol=1e-12),(a,b);errors.append(float(np.max(np.abs(np.asarray(a)-b))))
 for c in ledger['cases']:
  i=c['i'];case=R.CASES[i]
  if ids is not None and i not in ids:continue
  times=unpack(c['times']);j=0;fit=arch[i]['fit'] if raw else R.calibrate(case,i);rows=fit['rows'];rows={a:[dict(p) for p in rows[a]] for a in FITKEYS}
  for a in FITKEYS:
   for p in rows[a]:p['s']=float(times[j]);j+=1
  opt=float(times[j]);j+=1;alloc=R.choose(rows);q=alloc['q']
  for v in q.values():v['fit_s']+=opt
  compare(q,c['q']);co=[]
  for h in range(2):
   rr={a:[] for a in R.ARMS}
   for a in R.ARMS:
    for k in range(q[a]['n']):
     p=dict(arch[i]['cohorts'][h]['rows'][a][k]) if raw else R.panel(case,a,q[a],R.seed(i,2+h,k*100+20*R.ARMS.index(a)));p['s']=float(times[j]);j+=1;rr[a].append(p)
   co.append(dict(rows=rr,summary=R.stats(rr,q)))
  assert j==len(times);tails={a:[max(p['parts'][k]['tail'] for h in co for p in h['rows'][a]) for k in (range(1,3) if a=='ml' else (1,))] for a in ('ml','w5r4','w7r8')};cell=dict(cohorts=co,bootstrap=R.bootstrap([h['rows'] for h in co],q,R.seed(i,5,0)),tails=tails);compare(endpoints(cell),{k:c[k] for k in ('eff','cost','bootstrap','tails')});rebuilt.append(cell);print('compact replay',i,'pass',flush=True)
 if ids is None:assert R.gate(rebuilt)==ledger['advance']
 return dict(comparisons=len(errors),max_abs_error=max(errors,default=0),mode='archived_values' if raw else 'regenerated_values',cases=len(rebuilt))

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=Path);p.add_argument('--ledger',type=Path,default=R.ROOT/'receipts/compact.json');p.add_argument('--cases',type=int,nargs='+');a=p.parse_args()
 if a.action=='make':a.ledger.write_text(json.dumps(make(a.raw),separators=(',',':'))+'\n')
 else:print(json.dumps(replay(json.loads(a.ledger.read_text()),json.load(gzip.open(a.raw,'rt')) if a.raw else None,a.cases),sort_keys=True))
