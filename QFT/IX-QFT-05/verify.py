import json,numpy as np
from pathlib import Path
p=Path(__file__).parent/'receipts'
m=json.load(open(p/'main.json'));a=json.load(open(p/'audit.json'));q=json.load(open(p/'quantum_compare.json'))
checks={}
checks['roster_complete']=len(m['cases'])==6 and len(a['audits'])==5 and len(q['rows'])==4
checks['seed_disjoint']=not(set(m['train']) & set(m['test']))
checks['sd_replay']=all(np.max(abs(np.std([r[k] for r in c['test']],axis=0,ddof=1)-s))<1e-12 for c in m['cases'] for k,s in c['sd'].items())
checks['beta_replay']=all(np.max(abs(np.array(r['hartree_fit'])-(np.array(r['raw'])-np.array(c['beta_g'])*r['gcenter'])))<1e-12 for c in m['cases'] for r in c['test'])
checks['symplectic']=max(c['symplectic_error'] for c in m['cases'])<1e-8
checks['harmonic_reference']=next(c['harmonic_gap'] for c in a['audits'] if c['l']==0)<1e-8
checks['expectation_refine']=max(c['ref_expectation_refinement'] for c in a['audits'])<1e-8
checks['transition_inverse']=max(c['transition_inverse_gap'] for c in a['audits'])<1e-8
checks['wick_identity']=max(c['wick_gap'] for c in a['audits'])<1e-10
checks['quantum_replay']=all(c['archived_replay_gap']<1e-8 for c in q['rows'])
checks['quantum_error_replay']=all(abs(float(np.max(abs(np.mean([r[k] for r in c['rows']],axis=0)-c['reference']['values'])))-c['max_error'][k])<1e-12 for c in q['rows'] for k in ('base','raw','cv'))
checks['finite']=all(np.isfinite(np.asarray(c['sd']['raw'])).all() for c in m['cases'])
checks={k:bool(v) for k,v in checks.items()};print(json.dumps(checks,indent=2));(p/'verify.json').write_text(json.dumps(checks,indent=2));assert all(checks.values())
