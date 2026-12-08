"""Verify IX-QFT-25 archived fit, panel identities, seed disjointness and direct replay."""
import gzip,json,sys
import numpy as np
import run as R

def verify(rec,direct=False):
 checks=0;seen=set();roots=0;panels=0;maxerr=0.
 def ok(v):
  nonlocal checks
  assert v;checks+=1
 def close(a,b):ok(np.allclose(a,b,rtol=1e-11,atol=1e-11))
 def compare(a,b):
  if isinstance(a,dict):
   ok(a.keys()==b.keys())
   for k in a:compare(a[k],b[k])
  elif isinstance(a,bool):ok(a==b)
  else:close(a,b)
 def distinct(s,m):
  nonlocal roots
  ok(s not in seen);seen.add(s);roots+=m
 def sample(r,m,s,k,raw=False):
  distinct(s,m);ok((r['m'],r['s'],r['k'])==(m,s,k));ok(r['t']>0 and np.isfinite(r['t']));ok(np.shape(r['y'])==(7,) and np.isfinite(r['y']).all());ok(np.abs(r['y']).max()<=r['tail']+1e-11)
  if raw:
   v,f,g=[np.asarray(r[key]) for key in ('v','f','g')];ok(v.shape==f.shape==g.shape==(m,7));close(v,f-g);close(v.mean(0),r['y']);close(np.abs(v).max(),r['tail'])
 def local(p,a,s,fit,paired=None):
  g=p['g'];d=p['d'];v=np.asarray(g['v']);ok(v.shape==(128,7) and np.isfinite(v).all());ok(g['t']>0);close(v.mean(0),g['y']);close(p['y'],np.asarray(g['y'])+d['y']);close(p['t'],g['t']+d['t'])
  if paired is None:
   seeds=list(range(s,s+6)) if a=='strat' else [s];ok(g['seeds']==seeds)
   for k,m in zip(seeds,(16,32,16,16,32,16) if a=='strat' else (128,)):distinct(k,m)
   sample(d,2,s+8,2,True)
  else:
   ok(a=='cv' and g['seeds']==paired['g']['seeds'] and d==paired['d']);u=R.uniform(case[0],128,s);f=R.features(u);close(g['feature_mean'],f.mean(0));close(v,np.asarray(paired['g']['v'])-f@np.asarray(fit['beta']));close(g['t'],paired['g']['t']+g['feature_t'])
  if a=='cv' and paired is None:
   f=R.features(R.uniform(case[0],128,s));close(g['feature_mean'],f.mean(0))
 def full(p,a,s,q):
  m,k=q[a]['m'];ok(len(p['parts'])==k)
  for j,r in enumerate(p['parts']):sample(r,m,s+j,1)
  close(p['y'],np.mean([r['y'] for r in p['parts']],0));close(p['t'],sum(r['t'] for r in p['parts']))
 ok(rec['parent']==R.PARENT and rec['pins']==R.PINS and rec['obs']==R.E.OBS);ids=[c['i'] for c in rec['cases']];ok(len(ids)==len(set(ids)));ok(rec['complete']==(set(ids)==set(range(4))))
 # Discrete midpoint polynomial moments and reflection identities on small exact grids.
 for b in (4,8,16,256):
  u=(np.arange(b)+.5)/b;z=2*u-1;close([z.mean(),(z*z).mean(),(z**3).mean(),(4*np.minimum(u,1-u)-1).mean()],[0,(1-b**-2)/3,0,0]);ok(np.array_equal(b-1-(b-1-np.arange(b)),np.arange(b)))
 for c in rec['cases']:
  i=c['i'];case=R.CASES[i];ok(tuple(c['case'])==case);p=c['pilot'];ok(len(p['rows'])==8 and p['t']>0)
  for j,r in enumerate(p['rows']):
   s=R.seed(i,1,j);distinct(s,128);ok(r['s']==s);ok(np.shape(r['u'])==(128,7) and np.shape(r['v'])==(128,7));ok(np.array_equal(r['u'],R.uniform(case[0],128,s)[:,:7]))
  compare(R.pilot_fit(p['rows']),p['fit']);fit=p['fit'];cal=c['cal'];q=cal['q'];k=0;ix={a:0 for a in cal['rows']}
  for j in range(2):
   for m in R.SIZES:
    sample(cal['rows']['full'][ix['full']],m,R.seed(i,2,k),1);ix['full']+=1;k+=20
   for a in R.LOC:
    local(cal['rows'][a][ix[a]],a,R.seed(i,2,k),fit);ix[a]+=1;k+=20
  ok(all(len(cal['rows'][a])==v for a,v in ix.items()));exp=R.choose(cal['rows'],p['t'])
  for z in exp.values():z['fit']+=cal['opt']
  compare(exp,q);ok(len(c['co'])==2)
  for h,co in enumerate(c['co']):
   rows=co['rows'];order=('single','block','std','anti','strat')
   for a in R.ARMS:ok(len(rows[a])==q[a]['n']);panels+=len(rows[a])
   for a in order:
    for j,panel in enumerate(rows[a]):
     s=R.seed(i,3+h,j*200)+20*order.index(a)
     if a in R.BASE:full(panel,a,s,q)
     else:
      local(panel,a,s,fit)
      if a=='std':local(rows['cv'][j],'cv',s,fit,panel)
   compare(R.stats(rows,q),co['summary'])
  compare(R.bootstrap(c['co'],q,R.seed(i,5,0)),c['boot']);compare(R.gates(c),c['gate'])
  if direct:
   s=R.seed(i,1,0);u=R.uniform(case[0],128,s);v,_,_=R.evaluate(case,u,0);w=R.E.evaluate(case,128,s,7,0)[0];close(v,w);close(v,p['rows'][0]['v']);maxerr=max(maxerr,float(np.abs(v-w).max()))
   uf=u[:8].copy();vf=R.evaluate(case,uf,0)[0];uf[:,0]=R.B-1-uf[:,0];vg=R.evaluate(case,uf,0)[0];close(vf,vg);maxerr=max(maxerr,float(np.abs(vf-vg).max()))
   for a in order:
    s=R.seed(i,3,20*order.index(a));old=c['co'][0]['rows'][a][0];fresh=R.fullpanel(case,*q[a]['m'],s) if a in R.BASE else R.singlelocal(case,a,s,fit);close(fresh['y'],old['y']);maxerr=max(maxerr,float(np.abs(np.asarray(fresh['y'])-old['y']).max()))
    if a not in R.BASE:close(fresh['g']['v'],old['g']['v']);close(fresh['d']['v'],old['d']['v'])
 ok(rec['gate']=={a:rec['complete'] and all(c['gate'][a] for c in rec['cases']) for a in R.CANDS});return dict(checks=checks,unique_component_seeds=len(seen),root_evaluations=roots,test_panels=panels,direct=direct,max_direct_abs_error=maxerr,complete=rec['complete'],gate=rec['gate'])
if __name__=='__main__':print(json.dumps(verify(json.load(gzip.open(R.ROOT/'receipts/run.json.gz','rt')),'--direct' in sys.argv),sort_keys=True))
