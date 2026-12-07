"""Verify archived allocation fits, seed separation, and metric replay."""
from experiment import *
import hashlib

def audit():
    raw=ROOT/'receipts'/'run.json'; x=json.loads(raw.read_text()); checks=0
    def check(ok):
        nonlocal checks
        assert ok, checks
        checks+=1
    check(len(x['cases'])==4 and len(x['fits'])==2)
    check(x['observables']==OBS)
    check(sum(EQUAL)==sum(FIXED)==M)
    train=set(); test=set()
    for i,f in enumerate(x['fits']):
        check(len(f['samples'])==FIT*B*2)
        check(all(np.isfinite(r['y']).all() and r['s']>0 for r in f['samples']))
        for r in f['samples']:
            check(r['seed'] not in train); train.add(r['seed'])
        v={}; c={}
        for m in (16,64):
            rows=[r for r in f['samples'] if r['m']==m]
            a=np.array([r['y'] for r in rows]).reshape(FIT,B,len(OBS))
            v[m]=a.var(0,ddof=1).sum(1)
            c[m]=np.median(np.array([r['s'] for r in rows]).reshape(FIT,B),axis=0)/m
            check(np.array_equal(v[m],f['v'+str(m)]))
        check(np.array_equal(c[64],f['cost_per_path']))
        a,slope,obj=allocate(v[16],v[64],c[64]); check(list(a)==f['allocation'])
        check(np.array_equal(slope,f['slope']) and obj==f['predicted_product'])
        check(sum(a)==M and all(m in POWERS for m in a))
    for i,c in enumerate(x['cases']):
        check(tuple(c['case'])==CASES[i] and c['fit_source']==i%2)
        f=x['fits'][c['fit_source']]; check(len(c['cohorts'])==2)
        for h,g in enumerate(c['cohorts']):
            check(len(g['rows'])==REPS)
            for r in g['rows']:
                seeds=set(range(r['seed'],r['seed']+B+1)); check(not seeds & (train|test)); test.update(seeds)
                check(set(r['arms'])==set(ARMS))
                check(all(np.isfinite(v['y']).all() and v['s']>0 for v in r['arms'].values()))
            check(summarize(g['rows'],f['training_s'])==g['summary'])
    report=dict(checks=checks,training_scrambles=len(train),heldout_seed_slots=len(test),arm_panels=4*2*REPS*4,raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest())
    print(json.dumps(report)); return report
if __name__=='__main__':
    (ROOT/'receipts'/'verify.json').write_text(json.dumps(audit(),indent=2)+'\n')
