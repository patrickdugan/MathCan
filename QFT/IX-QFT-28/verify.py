"""Replay proposal choice, support, weighted arithmetic, seeds, costs and bootstrap."""
import argparse,json
from fractions import Fraction
import numpy as np
import run as R

def verify(rec,direct=False):
 checks=0;seeds=set();roots=0;panels=0;err=0.
 def ok(x):
  nonlocal checks
  assert x;checks+=1
 def close(a,b):ok(np.allclose(a,b,rtol=1e-10,atol=1e-11))
 def compare(a,b):
  if isinstance(a,dict):
   ok(a.keys()==b.keys())
   for k in a:compare(a[k],b[k])
  elif isinstance(a,list) and a and isinstance(a[0],dict):
   ok(len(a)==len(b))
   for x,y in zip(a,b):compare(x,y)
  elif isinstance(a,bool):ok(a==b)
  else:close(a,b)
 def distinct(s):ok(s not in seeds);seeds.add(s)
 def comp(r,m,s,k,raw=False):
  nonlocal roots
  distinct(s);roots+=m;ok((r['m'],r['seed'],r['k'])==(m,s,k));ok(r['t']>0 and np.isfinite(r['t']));ok(np.shape(r['y'])==(7,) and np.isfinite(r['y']).all())
  if raw:
   v,f,g=[np.asarray(r[z]) for z in ('v','f','g')];ok(v.shape==f.shape==g.shape==(m,7));close(v,f-g);close(v.mean(0),r['y']);close(np.abs(v).max(),r['tail'])
 def loc(r,a,m,s,f,raw=False,shared=False):
  nonlocal roots
  if not shared:distinct(s)
  roots+=m;ok((r['m'],r['seed'],r['arm'])==(m,s,a));ok(r['t']>0 and np.isfinite(r['t']));ok(np.shape(r['y'])==(7,) and np.isfinite(r['y']).all())
  if raw:
   v,w,weights=[np.asarray(r[z]) for z in ('v','w','weights')];ok(v.shape==w.shape==(m,7) and weights.shape==(m,));ok(np.isfinite(v).all());close(v*weights[:,None],w);close(w.mean(0),r['y']);close(np.abs(v[:,4]).max(),r['raw_tail']);close(np.abs(w[:,4]).max(),r['tail'])
   if a in R.CANDS:
    fit=f[a[1:]];u=R.draw(case[0],m,s);vv,bins,wt=R.proposal(u,fit);ok(np.array_equal(bins,r['bins']));close(weights,wt);ok(np.all((weights>=.4)&(weights<=2)));ok(np.all(vv[:,fit['coord']]//(R.B//4)==bins))
   else:ok(r['bins'] is None and np.all(weights==1))
 def panel(r,a,m,k,s,f,raw=False,shared=False):
  if a in R.BASE:
   ok(len(r['parts'])==k)
   for j,z in enumerate(r['parts']):comp(z,m,s+j,1)
   close(r['y'],np.mean([z['y'] for z in r['parts']],0));close(r['t'],sum(z['t'] for z in r['parts']))
  else:
   loc(r['g'],a,m,s,f,raw,shared)
   if not shared:comp(r['d'],2,s+8,2,raw)
   close(r['y'],np.asarray(r['g']['y'])+r['d']['y']);close(r['t'],r['g']['t']+r['d']['t'])
 for c in R.COUNTS:
  ok(c.sum()==16 and min(c)>=2 and max(c)<=10);ok(sum(Fraction(int(x),16)*Fraction(4,int(x)) for x in c)==1)
  u=np.zeros((16,8),dtype=np.int64);u[:,-1]=np.arange(16)*(R.B//16);u[:,1]=R.B-1;v,b,w=R.proposal(u,dict(coord=1,counts=c));ok(np.array_equal(np.bincount(b,minlength=4),c));ok(np.array_equal(v[:,1],(b+1)*(R.B//4)-1));close(np.mean(w),1.)
 ok(rec['parent']==R.PARENT and rec['pins']==R.S.PINS and rec['obs']==R.E.OBS);ids=[c['i'] for c in rec['cases']];ok(len(set(ids))==len(ids));ok(rec['complete']==(set(ids)==set(range(4))))
 for c in rec['cases']:
  i=c['i'];case=R.CASES[i];ok(tuple(c['case'])==case);p=c['pilot'];f=p['fit'];ok(p['t']>0)
  for ph,name,n in ((1,'rows',8),(2,'audit',4)):
   ok(len(p[name])==n)
   for j,r in enumerate(p[name]):
    s=R.seed(i,ph,j);distinct(s);roots+=32;ok(r['seed']==s);ok(np.shape(r['bins'])==(32,6));ok(np.array_equal(r['bins'],R.draw(case[0],32,s)[:,1:7]//(R.B//4)));ok(all(r[k]>0 for k in ('draw','path','sweep')))
    for a in ('p4','exact'):ok(np.shape(r[a])==(32,7) and np.isfinite(r[a]).all())
  compare(R.fit(p['rows']),f);compare(R.audit_stats(p['audit'],f),p['audit_stats']);cal=c['cal'];q=cal['q'];rows=cal['rows'];ix={a:0 for a in rows};ts=R.tasks();j=0
  for h in range(3):
   rot=h*7
   for a,m in ts[rot:]+ts[:rot]:panel(rows[a][ix[a]],'single' if a=='full' else a,m,1,R.seed(i,3,j*16),f);ix[a]+=1;j+=1
  ok(all(len(rows[a])==v for a,v in ix.items()));qq=R.choose(rows,p['t'])
  for z in qq.values():z['fit']+=cal['opt']
  compare(qq,q);ok(len(c['co'])==2)
  for h,co in enumerate(c['co']):
   for a in R.ARMS:
    z=q[a];group=a[1:] if a in R.CANDS else a;rs=co['rows'][a];ok(len(rs)==z['n'] and R.N<=len(rs)<=64);panels+=len(rs)
    for j,r in enumerate(rs):
     s=R.seed(i,4+h,j*128+16*R.GROUPS.index(group));panel(r,a,z['m'],z['k'],s,f,True,a in R.CANDS)
     if a in R.CANDS:
      other=co['rows'][group][j];ok(r['d']==other['d']);ok(r['g']['seed']==other['g']['seed'] and r['g']['m']==other['g']['m'])
   compare(R.stats(co['rows'],q),co['summary'])
  compare(R.bootstrap(c['co'],q,R.seed(i,6,0)),c['boot']);ok(R.gate(c)==c['gate'])
  if direct:
   for ph,name in ((1,'rows'),(2,'audit')):
    r=p[name][0];z=R.both(case,R.seed(i,ph,0),32)
    for a in ('p4','exact'):close(r[a],z[a]);err=max(err,float(np.max(np.abs(np.asarray(r[a])-z[a]))))
   s=R.seed(i,0,99);n=case[0];x,p0,u=R.E.draw(n,4,s);xx,pp,uu=R.decode(n,R.draw(n,4,s,False));close(x,xx);close(p0,pp);close(u,uu)
   a=R.loc(case,'std',4,s,f,True);v=R.E.evaluate(case,4,s,7,0)[0];close(a['v'],v);err=max(err,float(np.abs(np.asarray(a['v'])-v).max()))
   for a in R.ARMS:
    r=c['co'][0]['rows'][a][0];group=a[1:] if a in R.CANDS else a;s=R.seed(i,4,16*R.GROUPS.index(group));z=q[a];fresh=R.fullpanel(case,z['m'],z['k'],s) if a in R.BASE else R.localpanel(case,a,z['m'],s,f,True)
    close(r['y'],fresh['y']);err=max(err,float(np.abs(np.asarray(r['y'])-fresh['y']).max()))
    if a not in R.BASE:
     for key in ('v','w','weights'):close(r['g'][key],fresh['g'][key]);err=max(err,float(np.max(np.abs(np.asarray(r['g'][key])-fresh['g'][key]))))
 ok(rec['gate']=={a:rec['complete'] and all(c['gate'][a] for c in rec['cases']) for a in R.CANDS});return dict(checks=checks,distinct_component_seeds=len(seeds),evaluated_roots=roots,test_panels=panels,direct=direct,direct_max_abs_error=err,complete=rec['complete'],gate=rec['gate'])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--direct',action='store_true');a=p.parse_args();print(json.dumps(verify(R.load(R.ROOT/'receipts/run.json.gz'),a.direct),sort_keys=True))
