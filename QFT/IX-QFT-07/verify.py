"""Receipt audit, independent of the trajectory implementation."""
import json, pathlib, numpy as np
P=pathlib.Path(__file__).parent/'receipts'
checks=0
for t in [4,8]:
    d=json.loads((P/f't{t}.json').read_text()); W=np.array(d['weights'])
    assert W.shape==(8,4,7) and np.isfinite(W).all() and np.min(W)>=-1e-9 and np.max(np.abs(W.sum(1)-1))<1e-9; checks+=1
    assert len(d['policy'])==8 and all(0<=k<=3 for k in d['policy']); checks+=1
    sets=[set(d['train']),set(d['test']),set(d['confirm']),{r['seed'] for r in d['transfer_rows']}]
    assert [len(s) for s in sets]==[6,12,8,8] and sum(map(len,sets))==len(set.union(*sets)); checks+=1
    for key,ss in zip(['test','confirm','transfer'],sets[1:]):
        rows=d[key+'_rows']; s=d[key+'_summary']; assert {r['seed'] for r in rows}==ss and len(rows)==len(ss); checks+=1
        for k in ['raw','discrete','mixture']:
            a=np.array([r[k] for r in rows]); cost=float(np.median([r[k+'_s'] for r in rows])); sd=a.std(0,ddof=1)
            assert a.shape==(len(ss),7) and np.isfinite(a).all() and cost>0
            assert np.allclose(a.mean(0),s[k]['mean'],rtol=1e-12,atol=1e-14) and np.allclose(sd,s[k]['sd'],rtol=1e-12,atol=1e-14)
            assert np.isclose(max(sd),s[k]['max_sd'],rtol=1e-12) and np.isclose(cost,s[k]['median_s'],rtol=1e-12); checks+=1
            q=s[k]; b=s['raw']; disc=s['discrete']; base=b['max_sd']**2*b['median_s']; variance=q['max_sd']**2
            assert np.isclose(q['amortized_efficiency'],base/(variance*cost),rtol=1e-12)
            assert np.isclose(q['one_shot_efficiency'],base/(variance*(cost+(0 if k=='raw' else d['training_s']))),rtol=1e-12)
            assert np.isclose(q['vs_discrete_efficiency'],disc['max_sd']**2*disc['median_s']/(variance*cost),rtol=1e-12); checks+=1
        assert s['mixture']['one_shot_efficiency']<1; checks+=1
    if t==4:
        assert d['test_summary']['mixture']['amortized_efficiency']<2 and d['confirm_summary']['mixture']['amortized_efficiency']<2; checks+=1
    assert d['transfer_summary']['mixture']['amortized_efficiency']<1; checks+=1
print(f'{checks}/{checks} receipt checks passed; no advancement')
