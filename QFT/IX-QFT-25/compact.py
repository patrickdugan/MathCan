"""Seeded numerical replay with original calibration times and rounded test costs."""
import argparse,base64,gzip,hashlib,json,zlib
import numpy as np
import run as R
KEYS=('full',)+R.LOC

def pack(x,d):return base64.b64encode(zlib.compress(np.asarray(x,dtype=d).tobytes(),9)).decode()
def unpack(x,d):return np.frombuffer(zlib.decompress(base64.b64decode(x)),dtype=d)
def endpoints(c):
 return [v[k] for h in c['co'] for a in R.CANDS for v in h['summary']['vs'][a].values() for k in ('eff','cubic','trace','cost')]+[x for a in R.CANDS for v in c['boot'][a].values() for x in v]
def make(raw):
 r=json.load(gzip.open(raw,'rt'));sha=hashlib.sha256(raw.read_bytes()).hexdigest()
 for c in r['cases']:
  cal=c['cal'];q=cal['q'];times=np.rint(np.array([p['t'] for h in c['co'] for a in R.ARMS for p in h['rows'][a]])*1e5);d='<u2' if times.max()<65536 else '<u4';ledger=dict(parent=R.PARENT,i=c['i'],raw_sha256=sha,cal=pack([p['t'] for a in KEYS for p in cal['rows'][a]]+[c['pilot']['t'],cal['opt']],'<f8'),counts=[q[a]['m']+[q[a]['n']] for a in R.BASE],dtype=d,test=pack(times,d),expected=pack(endpoints(c),'<f4'),coord=c['pilot']['fit']['coord'],gate=c['gate'])
  (R.ROOT/'receipts'/f'ledger{c["i"]}.json').write_text(json.dumps(ledger,separators=(',',':'))+'\n')
def replay(d,arch=None):
 i=d['i'];case=R.CASES[i];assert d['parent']==R.PARENT;ts=unpack(d['cal'],'<f8');rows={a:[] for a in KEYS};j=0
 for a in KEYS:
  for m in (R.SIZES*2 if a=='full' else (128,128)):rows[a].append(dict(m=m,t=float(ts[j])));j+=1
 assert j+2==len(ts);q=R.choose(rows,float(ts[j]));opt=float(ts[j+1]);fit=arch['pilot']['fit'] if arch else R.pilot(case,i)['fit'];assert fit['coord']==d['coord']
 for v in q.values():v['fit']+=opt
 assert [q[a]['m']+[q[a]['n']] for a in R.BASE]==d['counts'];times=unpack(d['test'],d['dtype']).astype(float)*1e-5;j=0;co=[]
 for h in range(2):
  src=arch['co'][h] if arch else R.cohort(case,i,h,q,fit);rr={a:[] for a in R.ARMS}
  for a in R.ARMS:
   for p in src['rows'][a]:rr[a].append(dict(y=p['y'],t=float(times[j])));j+=1
  co.append(dict(rows=rr,summary=R.stats(rr,q)))
 assert j==len(times);c=dict(co=co,boot=R.bootstrap(co,q,R.seed(i,5,0)));v=np.array(endpoints(c));expected=unpack(d['expected'],'<f4');assert np.allclose(v,expected,rtol=1e-3,atol=1e-10);assert R.gates(c)==d['gate'];return dict(case=i,comparisons=len(v),max_relative_error=float(np.max(np.abs(v-expected)/np.maximum(np.abs(expected),1e-30))),mode='archived_values' if arch else 'regenerated_values')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=R.Path);p.add_argument('--cases',type=int,nargs='+',default=list(range(4)));a=p.parse_args()
 if a.action=='make':make(a.raw)
 else:
  arch={c['i']:c for c in json.load(gzip.open(a.raw,'rt'))['cases']} if a.raw else {}
  for i in a.cases:print(json.dumps(replay(json.loads((R.ROOT/'receipts'/f'ledger{i}.json').read_text()),arch.get(i))),flush=True)
