"""Replay the fresh disjoint-seed audit without recalculating expensive trajectories."""
import run as E
import json,gzip,hashlib,numpy as np
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def main():
    old=json.load(gzip.open(ROOT/'receipts/run.json.gz'));fresh=json.load(gzip.open(ROOT/'receipts/confirm_audit.json.gz'));checks=0;seeds=set()
    def ck(x):
        nonlocal checks
        assert bool(x),checks+1
        checks+=1
    ck(fresh['old_sha256']==hashlib.sha256((ROOT/'receipts/run.json.gz').read_bytes()).hexdigest());ck(len(fresh['cases'])==len(E.CASES));ck(fresh['checks']==80)
    for c in old['cases']:
        for rows in c['fit']['rows'].values():seeds.update(r['seed'] for r in rows)
        seeds.update(r['seed'] for r in c['audit']['rows'])
        for h in c['cohorts']:
            for row in h['rows']:
                for arm in row['arms'].values():seeds.update(b['seed'] for b in arm['g_blocks']+arm['r_blocks'])
    for i,c in enumerate(fresh['cases']):
        ck(tuple(c['case'])==E.CASES[i]);ck(len(c['rows'])==4)
        for r in c['rows']:
            seed=r['seed'];ck(seed not in seeds);seeds.add(seed);ck(r['cv5']['seed']==r['cv7']['seed']==seed);ck(np.array_equal(r['cv5']['full'],r['cv7']['full']))
            for a in E.CVS:
                z=r[a];v=np.array(z['v']);f=np.array(z['full']);g=np.array(z['local']);ck(v.shape==f.shape==g.shape==(128,7));ck(np.isfinite(v).all());ck(np.array_equal(v,f-g));ck(np.allclose(v.mean(0),z['y'],rtol=1e-12,atol=1e-15));ck(z['s']>0)
        re=E.audit_summary(c['rows']);
        def walk(a,b):
            if isinstance(a,dict):
                ck(set(a)==set(b))
                for k in a:walk(a[k],b[k])
            else:ck(np.allclose(a,b,rtol=1e-12,atol=1e-15))
        walk(re,c['summary'])
    out={'checks':checks,'cases':len(fresh['cases']),'new_unique_seeds':20,'fresh_roots_per_case':512}
    (ROOT/'receipts/verify_confirm.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
if __name__=='__main__':main()
