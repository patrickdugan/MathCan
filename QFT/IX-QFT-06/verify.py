from pathlib import Path
import json,numpy as np
R=Path(__file__).parent/'receipts'
m=json.loads((R/'main.json').read_text());c=json.loads((R/'confirm.json').read_text());a=json.loads((R/'audit.json').read_text());ts=json.loads((R/'timestep.json').read_text())
checks={}
checks['three_main_cases']=len(m['cases'])==3 and all(len(r['rows'])==16 and len(r['training'])==6 for r in m['cases'])
checks['seed_disjointness']=not set(m['train'])&set(m['test']) and all(not ({r['seed'] for r in q['rows']}&(set(m['train'])|set(m['test']))) for q in c)
checks['confirmation_policy_binding']=all(q['policy']==next(r['policy'] for r in m['cases'] if all(q[k]==r[k] for k in ['n','l','J','t'])) for q in c)
checks['roundtrip']=a['score']['inverse_error']<1e-12
checks['score_finite_difference']=a['score']['max_error']<1e-5
checks['quadrature_identity']=max(q['max_ibp_gap'] for q in a['quadrature'])<1e-8
checks['quadrature_refinement']=max(q['max_refine_gap'] for q in a['quadrature'])<3e-5
checks['zero_score']=max(q['max_zero'] for q in a['quadrature'])<1e-10
ratios=[]
for q in m['cases']+c:
    v=q['summary'];raw=v['raw'];ad=v['adaptive'];rr=max(raw['corr_sd'])**2*raw['cost_s']/(max(ad['corr_sd'])**2*ad['cost_s']);ratios.append(rr)
checks['primary_failure_replayed']=ratios[1]<2 and ratios[3]<2
checks['late_pilot_replication']=min(ratios[2],ratios[4],ratios[5])>2
checks['paired_timestep']=all(np.max(np.abs(np.mean([np.array(r[k+'0.025'])-r[k+'0.0125'] for r in ts],axis=0)))<.001 for k in ['raw','adaptive'])
assert all(checks.values()),checks
out=dict(checks=checks,ratios=ratios);(R/'verify.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
