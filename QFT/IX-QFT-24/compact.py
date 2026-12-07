"""Portable ledger: exact calibration, 10-microsecond panel timing and float32 endpoints."""
import argparse,base64,gzip,hashlib,json,zlib
import run as A
np=A.np;R=A.R

def pack(x,dtype):return base64.b64encode(zlib.compress(np.asarray(x,dtype=dtype).tobytes(),9)).decode()
def unpack(x,dtype):return np.frombuffer(zlib.decompress(base64.b64decode(x)),dtype=dtype)
def endpoints(c):
 return [v[k] for h in c['cohorts'] for a in A.CV for v in h['summary']['vs'][a].values() for k in ('eff','cost_ratio')]+[x for a in A.CV for v in c['bootstrap'][a].values() for x in (v['eff'],*v['ci'])]+[c['audit']['summary'][k] for k in ('increment_fraction','g9_g7_ratio')]+[c['audit']['summary']['residual'][str(w)][k] for w in A.WR for k in ('trace_fraction','tail')]
def make(raw):
 d=json.load(gzip.open(raw,'rt'));sha=hashlib.sha256(raw.read_bytes()).hexdigest()
 for c in d['cases']:
  fit=c['fit'];cal=sorted((r for rows in fit['rows'].values() for r in rows),key=lambda r:r['seed']);times=np.rint(np.asarray([p['s'] for h in c['cohorts'] for a in A.ARMS for p in h['rows'][a]])*1e5);dtype='<u2' if times.max()<65536 else '<u4';q=fit['allocation']['q'];ledger=dict(parent=A.PARENT,i=c['i'],raw_sha256=sha,cal=pack([r['s'] for r in cal]+[fit['opt_s']],'<f8'),counts=[q[a]['m']+[q[a]['n']] for a in A.BASE],dtype=dtype,test=pack(times,dtype),expected=pack(endpoints(c),'<f4'))
  (A.ROOT/'receipts'/f'ledger{c["i"]}.json').write_text(json.dumps(ledger,separators=(',',':'))+'\n')
def replay(d,arch=None):
 i=d['i'];case=A.CASES[i];assert d['parent']==A.PARENT;ts=unpack(d['cal'],'<f8');tasks=A.tasks(case);rows={a:[] for a,_,_,_ in tasks};j=0
 for p in range(3):
  rot=p*3
  for a,m,w,k in tasks[rot:]+tasks[:rot]:rows[a].append(dict(m=m,s=float(ts[j])));j+=1
 assert j+1==len(ts);q=A.choose(rows)['q']
 for v in q.values():v['fit']+=float(ts[j])
 assert [q[a]['m']+[q[a]['n']] for a in A.BASE]==d['counts'];ts=unpack(d['test'],d['dtype']).astype(float)*1e-5;j=0;co=[]
 for h in range(2):
  src=arch['cohorts'][h] if arch else A.cohort(case,i,h,q);rr={}
  for a in A.ARMS:
   rr[a]=[]
   for p in src['rows'][a]:rr[a].append(dict(y=p['y'],s=float(ts[j])));j+=1
  co.append(dict(rows=rr,summary=R.stats(rr,q)))
 assert j==len(ts);c=dict(cohorts=co,bootstrap=R.bootstrap(co,q,A.seed(i,5,0)),audit=arch['audit'] if arch else A.audit(case,i));v=np.asarray(endpoints(c));expected=unpack(d['expected'],'<f4');assert np.allclose(v,expected,rtol=1e-3,atol=1e-10),(i,np.max(np.abs(v-expected)));return dict(case=i,comparisons=len(v),max_relative_error=float(np.max(np.abs(v-expected)/np.maximum(np.abs(expected),1e-30))))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=A.Path);p.add_argument('--cases',type=int,nargs='+',default=list(range(6)));a=p.parse_args()
 if a.action=='make':make(a.raw)
 else:
  arch={c['i']:c for c in json.load(gzip.open(a.raw,'rt'))['cases']} if a.raw else {}
  for i in a.cases:print(json.dumps(replay(json.loads((A.ROOT/'receipts'/f'ledger{i}.json').read_text()),arch.get(i))),flush=True)
