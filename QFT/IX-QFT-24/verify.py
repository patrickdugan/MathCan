"""Replay IX-QFT-24 receipts, allocations, seeds, statistics and direct kernel checks."""
import argparse,gzip,json
import numpy as np
import run as A
R=A.R

def verify(rec,direct=False):
 checks=0;seen=set();roots=0;panels=0;err=0.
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
 def distinct(s):ok(s not in seen);seen.add(s)
 def comp(r,m,s,w,k,raw=False):
  nonlocal roots
  distinct(s);ok((r['m'],r['seed'],r['w'],r['k'])==(m,s,w,k));roots+=m;ok(r['s']>0 and np.isfinite(r['s']));ok(np.shape(r['y'])==(7,) and np.isfinite(r['y']).all());ok(np.abs(r['y']).max()<=r['tail']+1e-12)
  if raw:
   v,f,g=[np.asarray(r[x]) for x in ('v','f','g')];ok(v.shape==f.shape==g.shape==(m,7));close(v,f-g);close(v.mean(0),r['y']);close(np.abs(v).max(),r['tail'])
 ok(rec['parent']==A.PARENT and rec['pins']==R.PINS and rec['obs']==A.E.OBS);ids=[c['i'] for c in rec['cases']];ok(len(ids)==len(set(ids)));ok(rec['complete']==(set(ids)==set(range(6))))
 for c in rec['cases']:
  i=c['i'];case=A.CASES[i];ok(tuple(c['case'])==case);a=c['audit'];ok(len(a['rows'])==A.AUDITS)
  for j,r in enumerate(a['rows']):
   s=A.seed(i,1,j);distinct(s);ok(r['seed']==s);roots+=A.AM
   for k,m in [('full',A.FM),('g7',A.AM),('g9',A.AM)]:ok(np.shape(r[k])==(m,7) and np.isfinite(r[k]).all())
  compare(A.audit_stats(a['rows']),a['summary']);ok(max(a['errors'])<1e-10);ok(all(v>0 for v in a['times'].values()))
  fit=c['fit'];rows=fit['rows'];q=fit['allocation']['q'];tasks=A.tasks(case);ix={a:0 for a in rows};serial=0
  for p in range(3):
   rot=p*3
   for a,m,w,k in tasks[rot:]+tasks[:rot]:comp(rows[a][ix[a]],m,A.seed(i,2,serial),w,k);ix[a]+=1;serial+=1
  ok(all(len(rows[a])==v for a,v in ix.items()));alloc=A.choose(rows)
  for z in alloc['q'].values():z['fit']+=fit['opt_s']
  compare(alloc,fit['allocation']);ok(len(c['cohorts'])==2)
  for h,co in enumerate(c['cohorts']):
   for w,rs in A.WR.items():
    gs=co['locals'][str(w)];ok(len(gs)==A.N);off=30+20*(w==9)
    for j,g in enumerate(gs):comp(g,128,A.seed(i,3+h,j*100)+off,w,0)
    for r in rs:
     a=f'w{w}r{r}';ok(q[a]['m']==[128,r] and q[a]['n']==A.N);z=co['rows'][a];ok(len(z)==A.N);panels+=len(z)
     for j,p in enumerate(z):
      d=p['residual'];g=gs[j];ok(p['local_index']==j);comp(d,r,A.seed(i,3+h,j*100)+off+1+rs.index(r),w,2,True);close(p['y'],np.asarray(g['y'])+d['y']);close(p['s'],g['s']+d['s'])
   for a in A.BASE:
    m,k=q[a]['m'];z=co['rows'][a];ok(len(z)==q[a]['n'] and 64<=len(z)<=128);panels+=len(z)
    for j,p in enumerate(z):
     ok(len(p['parts'])==k)
     for b,r in enumerate(p['parts']):comp(r,m,A.seed(i,3+h,j*100)+10*A.BASE.index(a)+b,case[0],1)
     close(p['y'],np.mean([r['y'] for r in p['parts']],0));close(p['s'],sum(r['s'] for r in p['parts']))
   compare(R.stats(co['rows'],q),co['summary'])
  compare(R.bootstrap(c['cohorts'],q,A.seed(i,5,0)),c['bootstrap'])
  if direct:
   ar=c['audit']['rows'][0]
   for w,rs in A.WR.items():
    v,f,g=A.E.evaluate(case,A.FM,ar['seed'],w,2)
    for x,y in ((f,ar['full']),(g,ar[f'g{w}'][:A.FM]),(v,np.asarray(ar['full'])-ar[f'g{w}'][:A.FM])):close(x,y);err=max(err,float(np.max(np.abs(x-y))))
    first=c['cohorts'][0]['locals'][str(w)][0];z=R.sample(case,128,first['seed'],w,0);close(z['y'],first['y'])
    for r in rs:
     d=c['cohorts'][0]['rows'][f'w{w}r{r}'][0]['residual'];z=R.sample(case,r,d['seed'],w,2,True)
     for k in ('y','v','f','g'):close(z[k],d[k]);err=max(err,float(np.max(np.abs(np.asarray(z[k])-d[k]))))
   for a in A.BASE:
    for d in c['cohorts'][0]['rows'][a][0]['parts']:z=R.sample(case,d['m'],d['seed'],case[0],1);close(z['y'],d['y'])
 ok(rec['gate']==A.gates(rec['cases']));return dict(checks=checks,seeds=len(seen),unique_roots=roots,test_panels=panels,direct=direct,direct_max_abs_error=err,complete=rec['complete'],gate=rec['gate'])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--direct',action='store_true');a=p.parse_args();print(json.dumps(verify(json.load(gzip.open(A.ROOT/'receipts/run.json.gz','rt')),a.direct),sort_keys=True))
