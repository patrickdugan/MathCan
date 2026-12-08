"""Portable timing ledger; regenerate numerical values with the frozen seed schedule."""
import argparse,base64,gzip,hashlib,json,zlib
import numpy as np
import run as R

def pack(x,dtype):return base64.b64encode(zlib.compress(np.asarray(x,dtype=dtype).tobytes(),9)).decode()
def unpack(x,dtype):return np.frombuffer(zlib.decompress(base64.b64decode(x)),dtype=dtype)
def endpoints(c):
 a=c['audit']['summary'];return [v[k] for h in c['co'] for x in R.CANDS for v in h['summary']['vs'][x].values() for k in ('eff','cubic','trace','cost')]+[x for name in R.CANDS for v in c['boot'][name].values() for x in (v['eff'],*v['ci'])]+[a['fraction'][4],a['trace_fraction'],*a['cubic_ci'],*a['trace_ci']]+[a['averages'][str(P)]['total_relative'][4] for P in (1,2,4,8)]
def make(raw):
 rec=json.load(gzip.open(raw,'rt'));sha=hashlib.sha256(raw.read_bytes()).hexdigest()
 for c in rec['cases']:
  fit=c['cal'];cal=sorted((r for rows in fit['rows'].values() for r in rows),key=lambda r:r['parts'][0]['seed']);ts=np.rint(np.asarray([p['t'] for h in c['co'] for a in R.ARMS for p in h['rows'][a]])*1e5);dtype='<u2' if ts.max()<65536 else '<u4';q=fit['alloc']['q'];ledger=dict(parent=R.PARENT,i=c['i'],raw_sha256=sha,cal=pack([r['t'] for r in cal]+[fit['opt']],'<f8'),counts=[[q[a][k] for k in ('m','k','n')] for a in R.ARMS],dtype=dtype,test=pack(ts,dtype),expected=pack(endpoints(c),'<f4'))
  (R.ROOT/'receipts'/f'ledger{c["i"]}.json').write_text(json.dumps(ledger,separators=(',',':'))+'\n')
def replay(d,arch=None):
 i=d['i'];case=R.CASES[i];assert d['parent']==R.PARENT;ts=unpack(d['cal'],'<f8');tasks=R.tasks();rows={a:[] for a,_ in tasks};j=0
 for h in range(2):
  rot=h*7
  for a,m in tasks[rot:]+tasks[:rot]:rows[a].append(dict(t=float(ts[j]),parts=[dict(m=m)]));j+=1
 assert j+1==len(ts);q=R.choose(rows)['q']
 for z in q.values():z['fit']+=float(ts[j])
 assert [[q[a][k] for k in ('m','k','n')] for a in R.ARMS]==d['counts'];ts=unpack(d['test'],d['dtype']).astype(float)*1e-5;j=0;co=[]
 for h in range(2):
  src=arch['co'][h] if arch else R.cohort(case,i,h,q);rr={}
  for a in R.ARMS:
   rr[a]=[]
   for p in src['rows'][a]:rr[a].append(dict(y=p['y'],t=float(ts[j])));j+=1
  co.append(dict(rows=rr,summary=R.stats(rr,q)))
 assert j==len(ts);c=dict(co=co,boot=R.bootstrap(co,q,R.seed(i,5,0)),audit=arch['audit'] if arch else R.audit(case,i));v=np.asarray(endpoints(c));expected=unpack(d['expected'],'<f4');assert np.allclose(v,expected,rtol=1e-3,atol=1e-10),(i,np.max(np.abs(v-expected)));return dict(case=i,comparisons=len(v),max_relative_error=float(np.max(np.abs(v-expected)/np.maximum(np.abs(expected),1e-30))))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=R.Path);p.add_argument('--cases',type=int,nargs='+',default=list(range(4)));a=p.parse_args()
 if a.action=='make':make(a.raw)
 else:
  arch={c['i']:c for c in json.load(gzip.open(a.raw,'rt'))['cases']} if a.raw else {}
  for i in a.cases:print(json.dumps(replay(json.loads((R.ROOT/'receipts'/f'ledger{i}.json').read_text()),arch.get(i))),flush=True)
