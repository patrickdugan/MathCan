"""Replay numerical kernel checks and independently recompute saved metrics."""
from experiment import *

def audit():
    checks=0; all_seeds=set(); errors=[]
    for i,case in enumerate(CASES):
        d=json.loads((R/f'case{i}.json').read_text()); seeds=[r['seed'] for r in d['rows']]
        assert list(case)==d['case'] and d['policy']==POLICY.tolist() and d['m']==M and d['dt']==DT;checks+=1
        assert seeds==SEEDS[i] and len(set(seeds))==12 and not (set(seeds)&all_seeds);all_seeds.update(seeds);checks+=1
        assert max(d['gate_errors'])<1e-10;checks+=1
        raw=d['summary']['raw'];baseline=raw['max_sd']**2*raw['median_s']
        for a in ARMS:
            vals=np.array([r[a]['corr'] for r in d['rows']]);cost=float(np.median([r[a]['s'] for r in d['rows']]));sd=vals.std(0,ddof=1);v=d['summary'][a]
            assert vals.shape==(12,7) and np.isfinite(vals).all() and cost>0;checks+=1
            assert np.allclose(vals.mean(0),v['mean'],rtol=1e-12,atol=1e-14) and np.allclose(sd,v['sd'],rtol=1e-12,atol=1e-14) and np.isclose(cost,v['median_s'],rtol=1e-12) and np.isclose(sd.max(),v['max_sd'],rtol=1e-12) and np.isclose(baseline/(sd.max()**2*cost),v['efficiency'],rtol=1e-12);checks+=1
        n,l,J,t=case;j,sites,mx,mp=params(n);x,p,u=draw(n,32,9000+i)
        for dt in (DT,DT/2):
            b,c,_=estimates(x,p,u,t,dt,l,J,j,sites,mx,mp,-1)
            for k in range(4):
                bb,cc=solve(x,p,u,t,dt,l,J,j,sites,mx,mp,np.full(BINS,k,dtype=np.int64),True);err=float(max(np.max(abs(bb-b)),np.max(abs(cc-c[:,k]))));assert err<1e-10;checks+=1;errors.append(dict(case=i,dt=dt,order=k,error=err))
    for i,d in zip((0,2),json.loads((R/'confirm.json').read_text())):
        seeds=[r['seed'] for r in d['rows']];assert seeds==list(range(8600+100*i,8616+100*i)) and not (set(seeds)&all_seeds) and list(CASES[i])==d['case'];all_seeds.update(seeds);checks+=1
        assert d['full_horizon_kernel_error']<1e-10;checks+=1
        for a in ('raw','strat_raw'):
            vals=np.array([r[a]['corr'] for r in d['rows']]);cost=float(np.median([r[a]['s'] for r in d['rows']]));sd=vals.std(0,ddof=1);v=d['summary'][a]
            assert vals.shape==(16,7) and np.isfinite(vals).all() and cost>0;checks+=1
            assert np.allclose(vals.mean(0),v['mean'],rtol=1e-12,atol=1e-14) and np.allclose(sd,v['sd'],rtol=1e-12,atol=1e-14) and np.isclose(cost,v['median_s'],rtol=1e-12) and np.isclose(sd.max(),v['max_sd'],rtol=1e-12);checks+=1
        v=d['summary'];assert np.isclose((v['raw']['max_sd']/v['strat_raw']['max_sd'])**2*v['raw']['median_s']/v['strat_raw']['median_s'],v['efficiency'],rtol=1e-12);checks+=1
    result=dict(checks=checks,full_horizon_kernel_comparisons=errors,max_kernel_gap=max(r['error'] for r in errors),unique_primary_and_confirmation_base_seeds=len(all_seeds));(R/'verify.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='full_horizon_kernel_comparisons'}))
if __name__=='__main__':audit()
