import json,numpy as np,csv,platform,sys
from pathlib import Path
R=Path(__file__).parent/'receipts'
read=lambda s:json.loads((R/s).read_text())
main=[read('main_2.json'),read('main_32.json')];rows=sum([x['rows'] for x in main],[]);a=read('audit.json');stress=read('stress.json')
err=lambda x,u,v:float(np.max(np.abs(np.asarray(x[u])-x[v])))
assert len(rows)==360 and len(a['large'])==32 and len(stress)==126
assert all(np.isfinite(np.array(x['full'])).all() for x in rows+a['large']+stress)
assert max(x['error'] for x in a['fd'])<1e-6
assert a['uncoupled_offsite']==a['harmonic_correction']==0
small=[]
for n in (2,4):
 q=read(f'quantum_{n}.json')
 for l in (0.,.05,.2):
  for t in (2.,4.):
   z=sorted([r for r in q if r['l']==l and r['t']==t],key=lambda r:r['d']);u=[x for x in a['small'] if x['n']==n and x['l']==l and x['t']==t];b=np.array([x['b'] for x in u]);c=np.array([x['c'] for x in u]);v=np.array(z[-1]['values'] if l else u[0]['analytic']);cut=err(dict(a=z[-1]['values'],b=z[-2]['values']),'a','b');small.append(dict(n=n,lambda_=l,J=z[-1]['J'],t=t,cutoff=z[-1]['d'],basis_refinement=cut,baseline_error=float(np.max(abs(b.mean(0)-v))),corrected_error=float(np.max(abs((b+c).mean(0)-v))),baseline_scramble_sd=float(np.max(b.std(0,ddof=1))),correction_scramble_sd=float(np.max(c.std(0,ddof=1))),reference_resolved=cut<.001))
large=[]
for l in (.05,.2):
 for rad in (1,2,3,4):
  u=[x for x in a['large'] if x['l']==l and x['R']==rad];large.append(dict(lambda_=l,J=u[0]['J'],t=4,R=rad,window=2*rad+5,insert_error=max(err(x,'insert','full') for x in u),window_error=max(err(x,'local','full') for x in u),paired_median_solver_speedup=float(np.median([x['full_s']/x['local_s'] for x in u])),correction_scramble_sd=float(np.max(np.std([x['corr'] for x in u],axis=0,ddof=1)))))
timing=[]
for n in (8,16,32,64):
 u=[x for x in a['timing'] if x['n']==n];f=float(np.median([x['wall'] for x in u if x['arm']=='full']));g=float(np.median([x['wall'] for x in u if x['arm']=='local']));timing.append(dict(n=n,full_s=f,local_s=g,speedup=f/g))
long=[]
for l,J,t in sorted(set((x['l'],x['J'],x['t']) for x in stress)):
 for rad in range(7):
  u=[x for x in stress if (x['l'],x['J'],x['t'],x['R'])==(l,J,t,rad)];long.append(dict(lambda_=l,J=J,t=t,R=rad,window_error=max(err(x,'local','full') for x in u),insert_error=max(err(x,'insert','full') for x in u),correction_scramble_sd=float(np.max(np.std([x['corr'] for x in u],axis=0,ddof=1)))))
for name,vals in [('small_reference',small),('large_refinement',large),('timing',timing),('stress_summary',long)]:
 with (R/f'{name}.csv').open('w') as f:
  w=csv.DictWriter(f,fieldnames=list(vals[0]));w.writeheader();w.writerows(vals)
summary=dict(main_comparisons=len(rows),refinement_comparisons=len(a['large']),stress_comparisons=len(stress),fd_max=max(x['error'] for x in a['fd']),uncoupled_offsite=a['uncoupled_offsite'],harmonic_correction=a['harmonic_correction'],small=small,large=large,timing=timing,stress=long)
(R/'summary.json').write_text(json.dumps(summary,indent=2));print('PASS: row counts, finite data, derivative finite differences, uncoupled and harmonic controls');print('518 paired radius panels; 3626 local observable comparisons')
