"""Archived receipt checks and direct fresh kernel regeneration for IX-QFT-27."""
import argparse,json,itertools
import numpy as np
import run as R
S=R.S;E=R.E

def verify(direct=False,only_a=False):
 checks=0;elements=0;seeds=set();roots=0;panels=0;err=0.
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
 def distinct(s):ok(s not in seeds);seeds.add(s)
 def component(c,m,s,kind,P,mode,raw=False):
  nonlocal roots
  distinct(s);ok((c['m'],c['seed'],c['kind'],c['P'],c['mode'])==(m,s,kind,P,mode));roots+=m;ok(c['t']>0 and np.isfinite(c['t']));ok(np.shape(c['y'])==(7,) and np.isfinite(c['y']).all());ok(np.abs(c['y']).max()<=c['tail']+1e-12)
  if raw and kind!=1:
   v=np.asarray(c['v']);ok(v.shape==(m,7) and np.isfinite(v).all());close(v.mean(0),c['y']);close(np.abs(v).max(),c['tail'])
   if kind==2:close(v,np.asarray(c['full'])-np.asarray(c['local']))
 def panel(c,a,m,k,s,mode,raw=False):
  if a in R.BASE:
   ok(len(c['parts'])==k)
   for j,r in enumerate(c['parts']):component(r,m,s+j,1,1,0)
   y=np.mean([z['y'] for z in c['parts']],0)
  else:
   ok(len(c['parts'])==2);component(c['parts'][0],m,s,0,R.P[a],mode if a=='exact' else 0,raw);component(c['parts'][1],2,s+8,2,1,0,raw);y=np.sum([z['y'] for z in c['parts']],0)
  close(c['y'],y);close(c['t'],sum(z['t'] for z in c['parts']))
 ok(S.NT==560);ok(np.unique(S.LUT).size==S.NT)
 for i,j,k in itertools.product(range(S.D),repeat=3):ok(len({S.LUT[a,b,c] for a,b,c in itertools.permutations((i,j,k))})==1)
 a=[R.load(R.ROOT/'receipts'/f'a{i}.json.gz') for i in range(4)]
 for i,c in enumerate(a):
  case=R.CASES[i];ok(tuple(c['case'])==case and c['i']==i);ok(len(c['rows'])==32)
  for j,r in enumerate(c['rows']):
   s=R.seed(i,1,j//4);ok(r['seed']==s and r['root']==j%4)
   if j%4==0:distinct(s)
   roots+=1;ok(0<=r['offset']<64 and r['path']>0 and r['draw']>0);ok(set(r['times'])==set(R.ENG) and all(t>0 for t in r['times'].values()))
   f=np.asarray(r['forward']);d=np.asarray(r['der_ref']);ok(f.shape==(64,7) and d.shape==(128,5,3,2));ok(np.isfinite(f).all() and np.isfinite(d).all())
   for z in ('dense','packed'):
    v=np.asarray(r[z]);dd=np.asarray(r['der_'+z]);ok(v.shape==f.shape and dd.shape==d.shape);e=dict(response=R.discrepancy(v,f),coord=R.discrepancy(dd,d));compare(e,r['errors'][z]);ok(max(e[k]['scaled'] for k in e)<=1);elements+=v.size+dd.size
   ok(r['coord_reference']['scaled']<=1)
  compare(R.kernel_summary(c['rows']),c['summary'])
  if direct:
   n,l,J,t=case;row=c['rows'][0];x,p,u=E.draw(n,4,row['seed']);X,pf,h=E.path(x[0],p[0],t,E.DT,l,J);f,d=S.forward_all(X,pf,h,t,l,J)
   for got,want in ((f,row['forward']),(d,row['der_ref'])):close(got,want);err=max(err,float(np.abs(got-want).max()))
   for name in ('dense','packed'):
    v,dd=S.sweep(X,pf,h,t,l,J,name=='packed')
    for got,want in ((v,row[name]),(dd,row['der_'+name])):close(got,want);err=max(err,float(np.abs(got-want).max()))
   v=S.forward_pairs(X,pf,h,t,l,J,64,row['offset']);ok(R.discrepancy(v,np.roll(f,-row['offset'],axis=0))['scaled']<=1)
 chosen=R.select(a);ok(chosen=='packed' or chosen=='dense');mode=2 if chosen=='packed' else 1
 summary=R.load(R.ROOT/'receipts'/'summary.json.gz');ok(summary['chosen']==chosen and summary['parent']==R.PARENT and summary['pins']==S.PINS)
 for c,ref in zip(a,summary['a']):compare(c['summary'],ref['summary'])
 if not only_a:
  for i in range(4):
   c=R.load(R.ROOT/'receipts'/f'b{i}.json.gz');case=R.CASES[i];ok(tuple(c['case'])==case and c['i']==i and c['mode']==mode);fit=c['cal'];q=fit['alloc']['q'];ix={a:0 for a in fit['rows']};ts=R.tasks();j=0
   for h in range(3):
    rot=h*7
    for name,m in ts[rot:]+ts[:rot]:panel(fit['rows'][name][ix[name]],'single' if name=='full' else name,m,1,R.seed(i,2,j*16),mode);ix[name]+=1;j+=1
   ok(all(len(fit['rows'][a])==k for a,k in ix.items()));alloc=R.choose(fit['rows'])
   for z in alloc['q'].values():z['fit']+=fit['opt']
   compare(alloc,fit['alloc']);ok(len(c['co'])==2)
   for h,co in enumerate(c['co']):
    for name in R.ARMS:
     z=q[name];ok(len(co['rows'][name])==z['n'] and R.N<=z['n']<=64);panels+=z['n']
     for j,r in enumerate(co['rows'][name]):panel(r,name,z['m'],z['k'],R.seed(i,3+h,128*j+16*R.ARMS.index(name)),mode,True)
    compare(R.stats(co['rows'],q),co['summary'])
   compare(R.bootstrap(c['co'],q,R.seed(i,5,0)),c['boot']);ok(R.gate(c)==c['gate']);compare(summary['b'][i]['boot'],c['boot']);ok(summary['b'][i]['gate']==c['gate'])
   if direct:
    for name in R.ARMS:
     r=c['co'][0]['rows'][name][0];z=q[name];fresh=R.panel(case,name,z['m'],z['k'],R.seed(i,3,16*R.ARMS.index(name)),mode,True);close(r['y'],fresh['y']);err=max(err,float(np.abs(np.asarray(r['y'])-fresh['y']).max()))
     for a0,b0 in zip(r['parts'],fresh['parts']):
      for k in ('y','v','full','local','tail'):
       if k in a0:close(a0[k],b0[k]);err=max(err,float(np.abs(np.asarray(a0[k])-b0[k]).max()))
  ok(summary['complete'] and summary['global_gate']==all(c['gate'] for c in summary['b']))
 return dict(checks=checks,derivative_response_elements=elements,seeds=len(seeds),unique_roots=roots,test_panels=panels,direct=direct,direct_max_abs_error=err,only_a=only_a,chosen=chosen,global_gate=summary['global_gate'] if not only_a else None)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--direct',action='store_true');p.add_argument('--only-a',action='store_true');args=p.parse_args();print(json.dumps(verify(args.direct,args.only_a),sort_keys=True))
