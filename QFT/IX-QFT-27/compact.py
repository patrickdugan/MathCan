"""Lossless original timing ledger and seeded replay; compact endpoints are float64."""
import argparse,base64,hashlib,json,zlib
import numpy as np
import run as R

def pack(a):return base64.b64encode(zlib.compress(np.asarray(a,dtype='<f8').tobytes(),9)).decode()
def unpack(a):return np.frombuffer(zlib.decompress(base64.b64decode(a)),dtype='<f8')
def endpoints(c):return [v[k] for h in c['co'] for v in h['summary']['vs'].values() for k in ('eff','cubic','trace','cost')]+[x for v in c['boot'].values() for x in (v['eff'],*v['ci'])]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def make(i):
 ap=R.ROOT/'receipts'/f'a{i}.json.gz';a=R.load(ap);ledger=dict(i=i,parent=R.PARENT,a_sha=sha(ap),a_t=pack([[r['draw'],r['path']]+[r['times'][name] for name in R.ENG] for r in a['rows']]),a_errors=[a['summary'][z]['errors'] for z in ('dense','packed')],a_abs=[a['summary'][z]['max_abs'] for z in ('dense','packed')],a_ref_error=a['summary']['ref_coord_error'])
 bp=R.ROOT/'receipts'/f'b{i}.json.gz'
 if bp.exists():
  b=R.load(bp);fit=b['cal'];cal=sorted((r for rows in fit['rows'].values() for r in rows),key=lambda r:r['parts'][0]['seed']);q=fit['alloc']['q'];ledger.update(b_sha=sha(bp),mode=b['mode'],cal=pack([r['t'] for r in cal]+[fit['opt']]),counts=[[q[a][k] for k in ('m','k','n')] for a in R.ARMS],test=pack([r['t'] for h in b['co'] for a in R.ARMS for r in h['rows'][a]]),expected=pack(endpoints(b)),gate=b['gate'])
 (R.ROOT/'receipts'/f'ledger{i}.json').write_text(json.dumps(ledger,separators=(',',':'))+'\n')
def replay(d,raw=False,only_a=False):
 transfer=d.get('transfer',False)
 if transfer:
  d=dict(d)
  for key in ('a_t','test'):
   if key in d:d[key]=pack(np.frombuffer(zlib.decompress(base64.b64decode(d[key])),dtype=d[key+'_dtype']).astype(float)*1e-5)
  d['expected']=pack(np.frombuffer(zlib.decompress(base64.b64decode(d['expected'])),dtype='<f4'))
 i=d['i'];case=R.CASES[i];assert d['parent']==R.PARENT;rows=[];a_t=unpack(d['a_t']).reshape(32,8)
 arch=R.load(R.ROOT/'receipts'/f'a{i}.json.gz') if raw else None
 if raw:assert sha(R.ROOT/'receipts'/f'a{i}.json.gz')==d['a_sha']
 n,l,J,t=case
 for j,z in enumerate(a_t):
  if arch:r=dict(arch['rows'][j])
  else:
   x,p,u=R.E.draw(n,4,R.seed(i,1,j//4));k=j%4;X,pf,h=R.E.path(x[k],p[k],t,R.E.DT,l,J);ref,der=R.S.forward_all(X,pf,h,t,l,J);offset=min(int(128*u[k]),127-int(128*u[k]));errors={}
   for name in ('dense','packed'):
    v,dd=R.S.sweep(X,pf,h,t,l,J,name=='packed');errors[name]=dict(response=R.discrepancy(v,ref),coord=R.discrepancy(dd,der))
   f=R.S.forward_pairs(X,pf,h,t,l,J,64,offset);r=dict(errors=errors,coord_reference=R.discrepancy(f,np.roll(ref,-offset,axis=0)))
  r.update(draw=float(z[0]),path=float(z[1]),times=dict(zip(R.ENG,map(float,z[2:]))));rows.append(r)
 a=R.kernel_summary(rows);assert all(a[name]['pass'] for name in ('dense','packed'));assert a['ref_coord_error']<=1
 for j,z in enumerate(('dense','packed')):
  assert np.allclose(list(a[z]['errors'].values()),list(d['a_errors'][j].values()),rtol=1e-9,atol=1e-8)
  assert np.allclose(list(a[z]['max_abs'].values()),list(d['a_abs'][j].values()),rtol=1e-9,atol=1e-13)
 out=dict(i=i,a_speed64={z:a[z]['speed64'] for z in ('dense','packed')})
 if only_a or 'b_sha' not in d:return out
 ts=unpack(d['cal']);tasks=R.tasks();rows={a:[] for a,_ in tasks};j=0
 for h in range(3):
  rot=h*7
  for a,m in tasks[rot:]+tasks[:rot]:rows[a].append(dict(t=float(ts[j]),parts=[dict(m=m)]));j+=1
 assert j+1==len(ts);q=R.choose(rows)['q']
 for z in q.values():z['fit']+=float(ts[j])
 assert [[q[a][k] for k in ('m','k','n')] for a in R.ARMS]==d['counts'];ts=unpack(d['test']);j=0;co=[]
 arch=R.load(R.ROOT/'receipts'/f'b{i}.json.gz') if raw else None
 if raw:assert sha(R.ROOT/'receipts'/f'b{i}.json.gz')==d['b_sha']
 for h in range(2):
  src=arch['co'][h] if arch else R.cohort(case,i,h,q,d['mode']);rr={}
  for a in R.ARMS:
   rr[a]=[]
   for p in src['rows'][a]:rr[a].append(dict(y=p['y'],t=float(ts[j])));j+=1
  co.append(dict(rows=rr,summary=R.stats(rr,q)))
 assert j==len(ts);c=dict(co=co,boot=R.bootstrap(co,q,R.seed(i,5,0)));v=np.asarray(endpoints(c));expected=unpack(d['expected']);assert np.allclose(v,expected,rtol=1e-3 if transfer else 1e-10,atol=1e-12);assert R.gate(c)==d['gate'];out.update(comparisons=len(v),max_abs_error=float(np.max(np.abs(v-expected))),max_relative_error=float(np.max(np.abs(v-expected)/np.maximum(np.abs(expected),1e-30))),gate=R.gate(c));return out
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',action='store_true');p.add_argument('--only-a',action='store_true');p.add_argument('--transfer',action='store_true');p.add_argument('--cases',type=int,nargs='+',default=list(range(4)));args=p.parse_args()
 for i in args.cases:
  if args.action=='make':make(i)
  else:print(json.dumps(replay(json.loads((R.ROOT/'receipts'/f'{"transfer" if args.transfer else "ledger"}{i}.json').read_text()),args.raw,args.only_a)),flush=True)
