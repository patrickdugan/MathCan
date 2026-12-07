"""Compact timing ledger: original calibration floats; test times rounded to microseconds."""
import argparse,base64,gzip,hashlib,json,zlib
import numpy as np
import run as R

def pack(v,dtype):return base64.b64encode(zlib.compress(np.asarray(v,dtype=dtype).tobytes(),9)).decode()
def unpack(v,dtype):return np.frombuffer(zlib.decompress(base64.b64decode(v)),dtype=dtype)
def endpoints(c):
 return [v[k] for h in c['cohorts'] for a in R.CV for v in h['summary']['vs'][a].values() for k in ('eff','cost_ratio')]+[v for a in R.CV for r in c['bootstrap'][a].values() for v in (r['eff'],*r['ci'])]+[c['audit']['summary'][str(w)][k] for w in R.WIDTHS for k in ('trace_fraction','tail','q99','top1_abs_fraction')]
def make(raw):
 rec=json.load(gzip.open(raw,'rt'));sha=hashlib.sha256(raw.read_bytes()).hexdigest()
 for c in rec['cases']:
  fit=c['fit'];cal=sorted((r for rows in fit['rows'].values() for r in rows),key=lambda r:r['seed']);times=[p['s'] for h in c['cohorts'] for a in R.ARMS for p in h['rows'][a]];d=dict(parent=R.PARENT,i=c['i'],raw_sha256=sha,cal=pack([r['s'] for r in cal]+[fit['opt_s']],'<f8'),counts=[fit['allocation']['q'][a]['m']+[fit['allocation']['q'][a]['n']] for a in R.BASE],test=pack(np.rint(np.asarray(times)*1e6),'<u4'),expected=pack(endpoints(c),'<f4'))
  (R.ROOT/'receipts'/f'ledger{c["i"]}.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
def replay(d,arch=None):
 i=d['i'];case=R.CASES[i];assert d['parent']==R.PARENT;times=unpack(d['cal'],'<f8');tasks=[('full',m,case[0],1) for m in R.SIZES]+[(f'g{w}',128,w,0) for w in R.WIDTHS]+[(f'w{w}r{r}',r,w,2) for w in R.WIDTHS for r in R.RS];rows={a:[] for a,_,_,_ in tasks};j=0
 for p in range(3):
  rot=p*5
  for a,m,w,k in tasks[rot:]+tasks[:rot]:rows[a].append(dict(m=m,s=float(times[j])));j+=1
 assert j+1==len(times);q=R.choose(rows)['q']
 for r in q.values():r['fit']+=float(times[j])
 assert [q[a]['m']+[q[a]['n']] for a in R.BASE]==d['counts'];ts=unpack(d['test'],'<u4').astype(float)*1e-6;j=0;co=[]
 for h in range(2):
  src=arch['cohorts'][h] if arch else R.cohort(case,i,h,q);rr={}
  for a in R.ARMS:
   rr[a]=[]
   for p in src['rows'][a]:rr[a].append(dict(y=p['y'],s=float(ts[j])));j+=1
  co.append(dict(rows=rr,summary=R.stats(rr,q)))
 assert j==len(ts);cell=dict(cohorts=co,bootstrap=R.bootstrap(co,q,R.seed(i,5,0)),audit=arch['audit'] if arch else R.audit(case,i));v=np.asarray(endpoints(cell));expected=unpack(d['expected'],'<f4');assert np.allclose(v,expected,rtol=1e-4,atol=1e-10),(i,np.max(np.abs(v-expected)));return dict(case=i,comparisons=len(v),max_relative_error=float(np.max(np.abs(v-expected)/np.maximum(np.abs(expected),1e-30))))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=R.Path);p.add_argument('--cases',type=int,nargs='+',default=list(range(4)));a=p.parse_args()
 if a.action=='make':make(a.raw)
 else:
  arch={c['i']:c for c in json.load(gzip.open(a.raw,'rt'))['cases']} if a.raw else {}
  for i in a.cases:print(json.dumps(replay(json.loads((R.ROOT/'receipts'/f'ledger{i}.json').read_text()),arch.get(i))),flush=True)
