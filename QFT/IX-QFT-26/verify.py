"""Replay frozen allocation, seed schedule, all panel arithmetic and kernel checks."""
import argparse,gzip,json
import numpy as np
import run as R

def verify(rec,direct=False):
 checks=0;seen=set();roots=0;pairs=0;panels=0;err=0.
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
 def comp(r,m,s,kind,P=1,raw=False):
  nonlocal roots,pairs
  distinct(s);ok((r['m'],r['seed'],r['kind'],r['P'])==(m,s,kind,P));roots+=m;pairs+=m*(2 if kind==2 else P);ok(r['t']>0 and np.isfinite(r['t']));ok(np.shape(r['y'])==(7,) and np.isfinite(r['y']).all());ok(np.abs(r['y']).max()<=r['tail']+1e-12)
  if raw and kind==0:
   v=np.asarray(r['cubic']);ok(v.shape==(m,) and np.isfinite(v).all());close(v.mean(),r['y'][4]);ok(np.abs(v).max()<=r['tail']+1e-12)
  if raw and kind==2:
   v,f,g=[np.asarray(r[k]) for k in ('v','full','local')];ok(v.shape==f.shape==g.shape==(m,7));close(v,f-g);close(v.mean(0),r['y']);close(np.abs(v).max(),r['tail'])
 def check_panel(r,a,m,k,s,raw=False):
  if a in R.BASE:
   ok(len(r['parts'])==k)
   for j,d in enumerate(r['parts']):comp(d,m,s+j,1)
   y=np.mean([d['y'] for d in r['parts']],0)
  else:
   ok(len(r['parts'])==2);comp(r['parts'][0],m,s,0,R.PAIR[a],raw);comp(r['parts'][1],2,s+8,2,raw=raw);y=np.sum([d['y'] for d in r['parts']],0)
  close(y,r['y']);close(sum(d['t'] for d in r['parts']),r['t'])
 for P in (1,2,4,8):
  k=np.arange(128);j=np.minimum(k,127-k);nodes=(j[:,None]+64//P*np.arange(P))%64;ok(np.array_equal(np.bincount(nodes.ravel(),minlength=64),np.full(64,2*P)));ok(all(len(set(row))==P for row in nodes))
 ok(rec['parent']==R.PARENT and rec['pins']==R.PINS and rec['obs']==R.E.OBS);ids=[c['i'] for c in rec['cases']];ok(len(ids)==len(set(ids)));ok(rec['complete']==(set(ids)==set(range(4))))
 for c in rec['cases']:
  i=c['i'];case=R.CASES[i];ok(tuple(c['case'])==case);a=c['audit'];s=R.seed(i,1,0);distinct(s);ok(a['seed']==s);v=np.asarray(a['v']);ok(v.shape==(R.AUDIT,64,7) and np.isfinite(v).all());roots+=R.AUDIT;pairs+=R.AUDIT*64;compare(R.audit_stats(v,R.seed(i,1,1)),a['summary']);ok(max(a['fold_error'],a['kernel_error'])<1e-9);ok(a['path_s']>0 and a['jet_s']>0)
  for P in (1,2,4,8):ok(a['summary']['averages'][str(P)]['mean_error']<1e-10)
  fit=c['cal'];rows=fit['rows'];q=fit['alloc']['q'];ts=R.tasks();ix={a:0 for a in rows};j=0
  for h in range(2):
   rot=h*7
   for name,m in ts[rot:]+ts[:rot]:check_panel(rows[name][ix[name]],'single' if name=='full' else name,m,1,R.seed(i,2,j*16));ix[name]+=1;j+=1
  ok(all(len(rows[name])==k for name,k in ix.items()));alloc=R.choose(rows)
  for z in alloc['q'].values():z['fit']+=fit['opt']
  compare(alloc,fit['alloc']);ok(len(c['co'])==2)
  for h,co in enumerate(c['co']):
   for name in R.ARMS:
    z=q[name];ok(len(co['rows'][name])==z['n'] and R.N<=z['n']<=96);panels+=z['n']
    for j,r in enumerate(co['rows'][name]):check_panel(r,name,z['m'],z['k'],R.seed(i,3+h,128*j+16*R.ARMS.index(name)),True)
   compare(R.stats(co['rows'],q),co['summary'])
  compare(R.bootstrap(c['co'],q,R.seed(i,5,0)),c['boot']);ok(R.gate(c)==c['gate'])
  if direct:
   n,l,J,t=case;x,p=R.iid(case,s);stride=round(t/R.E.DT)//256
   X,pf,h=R.E.path(x[0],p[0],t,R.E.DT,l,J);j=n//2
   for P in (1,2,4,8):
    want=np.mean([v[0,(17+k*(64//P))%64] for k in range(P)],0);got=R.multi(x[:1],p[:1],np.array([110]),t,l,J,P)[0];close(want,got);err=max(err,float(np.abs(want-got).max()))
   for name in R.ARMS:
    r=c['co'][0]['rows'][name][0];z=q[name];fresh=R.panel(case,name,z['m'],z['k'],R.seed(i,3,16*R.ARMS.index(name)),True);close(r['y'],fresh['y']);err=max(err,float(np.abs(np.asarray(r['y'])-fresh['y']).max()))
    for d,f in zip(r['parts'],fresh['parts']):
     for key in ('y','tail','cubic','v','full','local'):
      if key in d:close(d[key],f[key]);err=max(err,float(np.max(np.abs(np.asarray(d[key])-f[key]))))
    if name=='std':
     d=r['parts'][0];want=R.E.evaluate(case,d['m'],d['seed'],7,0)[0];got=R.local_values(case,d['m'],d['seed'],1);close(want,got);err=max(err,float(np.abs(want-got).max()))
 ok(rec['gate']=={a:rec['complete'] and all(c['gate'][a] for c in rec['cases']) for a in R.CANDS});return dict(checks=checks,distinct_component_seeds=len(seen),unique_roots=roots,node_pair_evaluations=pairs,test_panels=panels,direct=direct,direct_max_abs_error=err,complete=rec['complete'],gate=rec['gate'])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--direct',action='store_true');a=p.parse_args();print(json.dumps(verify(json.load(gzip.open(R.ROOT/'receipts/run.json.gz','rt')),a.direct),sort_keys=True))
