"""Replay with original calibration times, 0.1 ms panel-time and float32 endpoint ledger."""
import argparse,base64,hashlib,json,zlib
import numpy as np
import run as R

def pack(v,dtype):return base64.b64encode(zlib.compress(np.asarray(v,dtype=dtype).tobytes(),9)).decode()
def unpack(v,dtype):return np.frombuffer(zlib.decompress(base64.b64decode(v)),dtype=dtype)
def endpoints(c):return [v[k] for h in c['co'] for a in R.CANDS for v in h['summary']['vs'][a].values() for k in ('eff','cubic','trace','cost')]+[x for a in R.CANDS for v in c['boot'][a].values() for x in (v['eff'],*v['ci'])]
def make(c,sha):
 p=c['pilot'];f=c['cal'];rows=sorted((r for z in f['rows'].values() for r in z),key=lambda r:r['parts'][0]['seed'] if 'parts' in r else r['g']['seed']);q=f['q'];ts=np.rint(np.asarray([r['t'] for h in c['co'] for a in R.ARMS for r in h['rows'][a]])*1e4);dtype='<u2' if ts.max()<65536 else '<u4';return dict(i=c['i'],parent=R.PARENT,raw_sha256=sha,fit={a:{k:z[k] for k in ('coord','counts','pilot_ratio')} for a,z in p['fit'].items()},audit=p['audit_stats'],pilot_t=p['t'],cal=pack([r['t'] for r in rows]+[f['opt']],'<f8'),counts=[[q[a][k] for k in ('m','k','n')] for a in R.ARMS],dtype=dtype,test=pack(ts,dtype),expected=pack(endpoints(c),'<f4'),gate=c['gate'])
def replay(d,arch=None):
 i=d['i'];case=R.CASES[i];assert d['parent']==R.PARENT;f=d['fit'];p=arch['pilot'] if arch else R.pilot(case,i)
 for a in f:
  assert f[a]['coord']==p['fit'][a]['coord'] and f[a]['counts']==p['fit'][a]['counts'];assert np.isclose(f[a]['pilot_ratio'],p['fit'][a]['pilot_ratio'],rtol=1e-9,atol=1e-11);assert np.isclose(d['audit'][a]['ratio'],p['audit_stats'][a]['ratio'],rtol=1e-9,atol=1e-11)
 ts=unpack(d['cal'],'<f8');rows={a:[] for a,m in R.tasks()};j=0
 for h in range(3):
  t=R.tasks();rot=h*7
  for a,m in t[rot:]+t[:rot]:rows[a].append(dict(t=float(ts[j]),parts=[dict(m=m)]) if a=='full' else dict(t=float(ts[j]),g=dict(m=m)));j+=1
 assert j+1==len(ts);q=R.choose(rows,d['pilot_t'])
 for z in q.values():z['fit']+=float(ts[j])
 assert [[q[a][k] for k in ('m','k','n')] for a in R.ARMS]==d['counts'];ts=unpack(d['test'],d['dtype']).astype(float)*1e-4;j=0;co=[]
 for h in range(2):
  src=arch['co'][h] if arch else R.cohort(case,i,h,q,f);rr={}
  for a in R.ARMS:
   rr[a]=[]
   for r in src['rows'][a]:rr[a].append(dict(y=r['y'],t=float(ts[j])));j+=1
  co.append(dict(rows=rr,summary=R.stats(rr,q)))
 assert j==len(ts);c=dict(co=co,boot=R.bootstrap(co,q,R.seed(i,6,0)));v=np.asarray(endpoints(c));e=unpack(d['expected'],'<f4');assert np.allclose(v,e,rtol=1e-3,atol=1e-10);assert R.gate(c)==d['gate'];return dict(i=i,comparisons=len(v),max_relative_error=float(np.max(np.abs(v-e)/np.maximum(np.abs(e),1e-30))),gate=R.gate(c))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=R.Path);p.add_argument('--cases',type=int,nargs='+',default=list(range(4)));a=p.parse_args();r=R.load(a.raw) if a.raw else None;arch={c['i']:c for c in r['cases']} if r else {}
 for i in a.cases:
  path=R.ROOT/'receipts'/f'ledger{i}.json'
  if a.action=='make':path.write_text(json.dumps(make(arch[i],hashlib.sha256(a.raw.read_bytes()).hexdigest()),separators=(',',':'))+'\n')
  else:
   d=json.loads(path.read_text());assert not a.raw or d['raw_sha256']==hashlib.sha256(a.raw.read_bytes()).hexdigest();print(json.dumps(replay(d,arch.get(i))),flush=True)
