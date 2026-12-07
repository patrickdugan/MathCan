"""Replay archived metrics, verify frozen inputs and numerical identities."""
from experiment import *
import hashlib, csv

def main():
    data=json.loads(gzip.decompress((ROOT/'receipts/run.json.gz').read_bytes()))
    checks=0
    def check(x):
        nonlocal checks
        assert x, f'check {checks+1} failed'
        checks+=1
    def close(x,y):
        check(np.allclose(x,y,rtol=2e-13,atol=2e-15))
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        h,f=line.split();check(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h)
    for fn,expected in [('gym.py','463b2b7821465d4db94889fa58478d1b29d216a1'),('response.py','97a2db4eb8afc7cf8bea9122ef0765cc386e5d06')]:
        b=(ROOT.parent/'IX-QFT-06'/fn).read_bytes();check(hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==expected)
    check(data['base']==BASE); check(data['observables']==OBS);check(len(data['cases'])==len(CASES));seeds=set();table=[]
    for i,(case,c) in enumerate(zip(CASES,data['cases'])):
        check(list(case)==c['case']);n,l,J,t=case
        for K in ALL_K:
            idx=nodes(t,K);check(len(idx)==K);check(np.all(np.diff(idx)>0));check(np.all(idx>0));check(np.all(idx<t/DT));close(idx*DT/t,(np.arange(K)+.5)/K)
        check(len(c['audit_panels'])==A_REPS)
        for r in c['audit_panels']:
            check(r['seed'] not in seeds);seeds.add(r['seed']);check(r['aligned_max']<1e-10)
            for K in ALL_K:
                v=np.array(r['means'][str(K)]);check(v.shape==(A_M,7));check(np.isfinite(v).all())
            check(np.all(np.array(r['time_var'])>=0));check(np.all(np.array(r['ref_root_var'])>=0))
        audit=audit_summary(c['audit_panels'])
        for K in ALL_K[:-1]:
            for key,v in audit[str(K)].items():close(v,c['audit'][str(K)][key])
        for key in ('continuous_diff','prior_dt_diff','variance'):
            for k,v in audit[key].items():close(v,c['audit'][key][k])
        close(audit['aligned_max'],c['audit']['aligned_max']);check(len(c['cohorts'])==2)
        for h,co in enumerate(c['cohorts']):
            check(len(co['rows'])==REPS)
            for r in co['rows']:
                check(set(r['arms'])==set(ARMS))
                for a,p in r['arms'].items():
                    check(p['seed'] not in seeds);seeds.add(p['seed']);check(p['roots']*p['nodes']==M);check(p['s']>0);check(p['nodes']==(1 if a=='joint' else int(a[1:])))
                    check(len(p['y'])==len(p['max_abs'])==len(p['top_fraction'])==7);check(np.isfinite(p['y']).all());check(np.all(np.abs(p['y'])<=np.array(p['max_abs'])+1e-14));check(np.all((np.array(p['top_fraction'])>=0)&(np.array(p['top_fraction'])<=1+1e-14)))
            s=summary(co['rows'])
            for a in ARMS:
                for k,v in s[a].items():close(v,co['summary'][a][k])
                table.append(dict(case=i,n=n,lam=l,t=t,cohort=h,arm=a,eff=s[a]['eff'],trace_eff=s[a]['trace_eff'],max_sd=s[a]['max_sd'],median_s=s[a]['median_s'],bias_screen=0 if a=='joint' else audit[a[1:]]['max_screen']))
    # Fresh numerical controls, separate from the archived cohorts.
    n=9;x,p,u=draw(n,16,771202);idx=np.broadcast_to(nodes(4.,8),(16,8)).copy()
    v=call((n,0.,.4,4.),x,p,idx);check(np.array_equal(v,np.zeros_like(v)))
    v=call(CASES[0],x,p,idx);j,sites,mx,mp=params(n)
    for k in range(idx.shape[1]):
        _,w,_=estimates(x,p,idx[:,k]*DT/4,4.,DT,.2,.4,j,sites,mx,mp,0);close(v[:,k],w[:,0])
    gates={}
    for K in KS:
        a='k'+str(K);e=[co['summary'][a]['eff'] for c in data['cases'] for co in c['cohorts']];b=[c['audit'][str(K)]['max_screen'] for c in data['cases']];gates[a]=dict(primary_eff=min(e[:4]),transfer_eff=min(e[4:]),max_bias=max(b),advance=bool(min(e[:4])>=2 and min(e[4:])>=1 and max(b)<=.005))
    with (ROOT/'receipts/summary.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=table[0]);w.writeheader();w.writerows(table)
    out=dict(checks=checks,unique_seeds=len(seeds),test_panels=len(CASES)*2*REPS*len(ARMS),audit_panels=len(CASES)*A_REPS,gates=gates,all_passed=True)
    (ROOT/'receipts/verify.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
