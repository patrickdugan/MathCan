from tebd import *
from reference import quantum
from certificate import exp_upper,F
import mpmath as mp
mp.mp.dps=80
checks={}
for x in map(F,['0','0.1','1','2.5','20','100']):
 v=exp_upper(x); assert mp.mpf(v.numerator)/v.denominator>=mp.exp(mp.mpf(x.numerator)/x.denominator)
checks['exp_upper_samples']=6
q=quantum(2,8,.05,.15)[0];target=np.array(q['values']);rows=[]
for dt in [.1,.05,.025,.0125]:
 v=mps(2,8,.05,.15,2.,dt,8,0.);rows.append(dict(dt=dt,error=float(max(abs(np.array(v['values'])-target))),normdrift=v['maxnormdrift']))
assert rows[-1]['error']<rows[0]['error']/20
assert max(r['normdrift'] for r in rows)<1e-10
checks['same_cutoff_exact_tebd']=rows
r=json.loads((R/'controller.json').read_text());m=json.loads((R/'tebd.json').read_text());f=json.loads((R/'tebd_refine.json').read_text());cv=json.loads((R/'cv.json').read_text())
assert len(r)==10 and len(cv)==40 and len(m)+len(f)==19
assert max(v['maxnormdrift'] for v in m+f)<1e-10
acc=[v for v in r if v['choice'] is not None];assert len(acc)==6
assert max(v['ref_error'] for v in acc)<.01
assert not any(v['over_budget'] for v in r)
checks['controller']={'n':len(r),'accepted':len(acc),'max_audit_error':max(v['ref_error'] for v in acc),'max_paired_error':max(np.max(abs(np.array(v['paired']))) for v in acc),'max_wall_s':max(v['seconds'] for v in r),'budget_overruns':sum(v['over_budget'] for v in r),'reference_missing':sum(v['ref'] is None for v in r)}
checks['mps_max_norm_drift']=max(v['maxnormdrift'] for v in m+f)
checks['mps_max_discard_vector_bound_weak_fine']=max(v['discard_vector_bound'] for v in f)
(R/'verification.json').write_text(json.dumps(checks,indent=2));print(json.dumps(checks,indent=2))
