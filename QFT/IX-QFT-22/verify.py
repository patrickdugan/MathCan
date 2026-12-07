"""Check archived allocation, distinct seeds, residual identities and direct numerical replay."""
import argparse,gzip,json
from pathlib import Path
import numpy as np
import run as R

def verify(rec,direct=False):
 checks=0;seen=set();panels=0;roots=0;direct_max=0.
 def ok(v):
  nonlocal checks
  assert v;checks+=1
 def close(a,b):ok(np.allclose(a,b,rtol=1e-11,atol=1e-12))
 def compare(a,b):
  if isinstance(a,dict):
   ok(a.keys()==b.keys())
   for k in a:compare(a[k],b[k])
  elif isinstance(a,bool):ok(a==b)
  else:close(a,b)
 def comp(r,s,m,k,raw=False):
  nonlocal roots
  ok(r['seed']==s and s not in seen);seen.add(s);ok(r['m']==m and r['kind']==k);ok(np.isfinite(r['s']) and r['s']>0);y=np.asarray(r['y']);ok(y.shape==(7,) and np.isfinite(y).all());ok(r['tail']>=0 and np.abs(y).max()<=r['tail']+1e-12);roots+=m
  if raw:
   v,lo,hi=[np.asarray(r[x]) for x in ('v','lo','hi')];ok(v.shape==lo.shape==hi.shape==(m,7));close(v.mean(0),y);close(np.abs(v).max(),r['tail']);close(v,lo if k==0 else hi-lo)
 def parts(p,a,q,s):
  nonlocal panels
  m=q.get('m',[])
  if a=='single':exp=[(s,m[0],3,False)]
  elif a=='block':exp=[(s+k,m[0],3,False) for k in range(m[1])]
  elif a=='w5r4':exp=[(s,128,0,False),(s+8,4,4,True)]
  elif a=='w7r8':exp=[(s,128,5,False),(s+8,8,2,True)]
  else:exp=[(s+8*k,m[k],k,k>0) for k in range(3)]
  ok(len(p['parts'])==len(exp))
  for r,args in zip(p['parts'],exp):comp(r,*args)
  y=np.array([r['y'] for r in p['parts']]);close(p['y'],y.mean(0) if a=='block' else y.sum(0));ok(p['s']>=sum(r['s'] for r in p['parts']));panels+=1
 ok(rec['parent']==R.PARENT and rec['pins']==R.PINS);ok(rec['obs']==R.E.OBS);ids=[c['i'] for c in rec['cases']];ok(ids==rec['requested'][:len(ids)] and len(set(ids))==len(ids))
 for c in rec['cases']:
  i=c['i'];case=R.CASES[i];ok(tuple(c['case'])==case);fit=c['fit'];rows=fit['rows'];q=fit['allocation']['q'];ix={a:0 for a in rows};k=0
  for j in range(2):
   for m in (4,8,16,32,64,128):comp(rows['full'][ix['full']],R.seed(i,1,k),m,3);ix['full']+=1;k+=1
   for a in ('w5r4','w7r8'):parts(rows[a][ix[a]],a,{},R.seed(i,1,k*32+1000));ix[a]+=1;k+=1
   for kind,(a,g) in enumerate(zip(R.LEVELS,R.GRID)):comp(rows[a][ix[a]],R.seed(i,1,k),g[0],kind);ix[a]+=1;k+=1
  for j in range(8):
   for kind,(a,g) in enumerate(zip(R.LEVELS,R.GRID)):comp(rows[a][ix[a]],R.seed(i,1,k),g[-1],kind,True);ix[a]+=1;k+=1
  ok(all(len(rows[a])==v for a,v in ix.items()));alloc=R.choose(rows)
  for r in alloc['q'].values():r['fit_s']+=fit['opt_s']
  compare(alloc,fit['allocation']);ok(len(c['cohorts'])==2)
  for h,co in enumerate(c['cohorts']):
   for a in R.ARMS:
    ok(len(co['rows'][a])==q[a]['n']);ok(24<=q[a]['n']<=64)
    for j,p in enumerate(co['rows'][a]):parts(p,a,q[a],R.seed(i,2+h,j*100+20*R.ARMS.index(a)))
   compare(R.stats(co['rows'],q),co['summary'])
  compare(R.bootstrap([h['rows'] for h in c['cohorts']],q,R.seed(i,5,0)),c['bootstrap']);tails={a:[max(p['parts'][k]['tail'] for h in c['cohorts'] for p in h['rows'][a]) for k in (range(1,3) if a=='ml' else (1,))] for a in ('ml','w5r4','w7r8')};compare(tails,c['tails']);ok(c['diagnostic']['seed']==R.seed(i,4,0));ok(max(c['diagnostic']['errors'])<1e-10);ok(all(t>0 for t in c['diagnostic']['times'].values()))
  if direct:
   d=R.diagnostic(case,i);direct_max=max(direct_max,max(d['errors']));ok(max(d['errors'])<1e-10)
   for a in R.ARMS:
    p=c['cohorts'][0]['rows'][a][0];fresh=R.panel(case,a,q[a],R.seed(i,2,20*R.ARMS.index(a)));close(fresh['y'],p['y']);direct_max=max(direct_max,float(np.max(np.abs(np.array(fresh['y'])-p['y']))))
    for v,w in zip(fresh['parts'],p['parts']):
     close(v['y'],w['y']);close(v['tail'],w['tail'])
     if 'v' in w:
      for name in ('v','lo','hi'):close(v[name],w[name])
 ok(rec['complete']==(set(ids)==set(range(4))));ok(rec['advance']==R.gate(rec['cases']))
 return dict(checks=checks,distinct_component_seeds=len(seen),calibration_and_test_roots=roots,test_panels=panels-4*len(ids),direct=direct,direct_max_abs_error=direct_max,complete=rec['complete'],advance=rec['advance'])

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('receipt',type=Path,nargs='?',default=R.ROOT/'receipts/run.json.gz');p.add_argument('--direct',action='store_true');a=p.parse_args();print(json.dumps(verify(json.load(gzip.open(a.receipt,'rt')),a.direct),sort_keys=True))
