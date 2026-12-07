"""Receipt replay plus independent sampler checks; no fitted policy."""
from experiment import *
import gzip, hashlib, csv
from scipy.special import gammainc
from math import isclose

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def gitsha(p):
    d=p.read_bytes();return hashlib.sha1(f'blob {len(d)}\0'.encode()+d).hexdigest()
def check_all():
    checks=0
    def ck(b):
        nonlocal checks
        assert bool(b), f'failed check {checks+1}'
        checks+=1
    r=ROOT/'receipts'; raw=r/'run.json'; gz=r/'run.json.gz'
    data=raw.read_bytes() if raw.exists() else gzip.decompress(gz.read_bytes()); d=json.loads(data)
    ck(d['config']['base']==BASE); ck(d['config']['arms']==list(ARMS)); ck(d['config']['cuts']==CUTS.tolist());ck(d['observables']==OBS)
    ck(len(d['cases'])==len(CASES)); ck(d['config']['M']==M and d['config']['REPS']==REPS and d['config']['B']==B and d['config']['K']==K and d['config']['DT']==DT)
    ck(gitsha(ROOT.parent/'IX-QFT-06'/'response.py')=='97a2db4eb8afc7cf8bea9122ef0765cc386e5d06');ck(gitsha(ROOT.parent/'IX-QFT-06'/'gym.py')=='463b2b7821465d4db94889fa58478d1b29d216a1')
    allseeds=set(); rows=[]; gate=True
    for i,c in enumerate(d['cases']):
        ck(tuple(c['case'])==CASES[i]); ck(len(c['cohorts'])==2)
        for h,co in enumerate(c['cohorts']):
            ck(len(co['rows'])==REPS)
            for k,row in enumerate(co['rows']):
                ck(row['seed']==1000000+i*100000+h*20000+k*1000);ck(set(row['arms'])==set(ARMS))
                for arm,v in row['arms'].items():
                    s=v['strata'];sp=spec(arm);ck(len(s)==len(sp));ck(sum(a['m'] for a in s)==M);ck(sum(a['w'] for a in s)==1.); ck(np.isfinite(v['s']) and v['s']>0)
                    for q,(a,b) in enumerate(zip(s,sp)):
                        ck(tuple(a[z] for z in ('b','k','w','m'))==b);ck(a['seed']==row['seed']+100*ARMS.index(arm)+q); ck(a['seed'] not in allseeds);allseeds.add(a['seed']);ck(len(a['y'])==len(OBS) and np.all(np.isfinite(a['y'])));ck(a['max_abs']>=np.max(np.abs(a['y']))-1e-12)
                    ck(np.allclose(v['y'],sum(np.array(a['y'])*a['w'] for a in s),atol=1e-15,rtol=1e-13))
            su=summarize(co['rows'])
            for a,v in su.items():
                for key,val in v.items():ck(np.allclose(val,co['summary'][a][key],atol=1e-15,rtol=1e-12))
                rows.append(dict(case=i,cohort=h,arm=a,max_sd=v['max_sd'],median_s=v['median_s'],sum_s=v['sum_s'],joint_eff=v['joint_eff'],time_eff=v['time_eff'],radial_joint_eff=v['radial_joint_eff'],joint_trace_eff=v['joint_trace_eff'],max_path_response=v['max_path_response']))
            if i<2:gate &= su['cross']['joint_eff']>=2 and su['cross']['time_eff']>=2
    # Independent seeds and analytic conditional moments for the Gaussian radius.
    n=13;j,sites,mx,mp=params(n);q=chi2.ppf(CUTS,10); cond_means=[];errmax=0.; moment_means=[];mean_vectors=[];second=[]
    for k in range(K):
        expectation=10*(gammainc(6,q[k+1]/2)-gammainc(6,q[k]/2))/MASS[k]
        means=[]; means_coord=[];second_coord=[]
        for s in range(8):
            x,p,u=radial_draw(n,1024,8000000+100*k+s,CUTS[k],CUTS[k+1]);z=np.column_stack((x-mx,p-mp))*np.sqrt(2);r2=(z[:,np.r_[sites,n+sites]]**2).sum(1)
            ck(np.all(r2>=q[k]-1e-10));ck(np.all(r2<=q[k+1]+1e-10));ck(np.all((u>=0)&(u<1)));ck(np.all(np.isfinite(z)))
            means.append(r2.mean());means_coord.append(z.mean(0));second_coord.append((z*z).mean(0))
        observed=float(np.mean(means));errmax=max(errmax,abs(observed-expectation));ck(abs(observed-expectation)<.05)
        cond_means.append(dict(k=k,analytic=float(expectation),observed=observed));mean_vectors.append(np.mean(means_coord,axis=0));second.append(np.mean(second_coord,axis=0))
    mix_mean=MASS@np.array(mean_vectors);mix_second=MASS@np.array(second); ck(np.max(abs(mix_mean))<.05);ck(np.max(abs(mix_second-1))<.10)
    # A harmonic control has exactly zero correction regardless of radial weighting.
    for a in ARMS:
        y=panel((9,0.,.4,2.),a,9000000+ARMS.index(a)*100);ck(np.max(np.abs(y['y']))==0.)
    ck(not gate or all(c['cohorts'][h]['summary']['cross']['joint_eff']>=2 and c['cohorts'][h]['summary']['cross']['time_eff']>=2 for c in d['cases'][:2] for h in range(2)))
    with (r/'summary.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    out=dict(checks=checks,passed=checks,gate=bool(gate),unique_stratum_seeds=len(allseeds),panels=len(d['cases'])*2*REPS*len(ARMS),conditional_radius_means=cond_means,max_radius_mean_error=errmax,max_mixture_mean_error=float(np.max(abs(mix_mean))),max_mixture_second_moment_error=float(np.max(abs(mix_second-1))),raw_sha256=hashlib.sha256(data).hexdigest())
    (r/'verify.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':check_all()
