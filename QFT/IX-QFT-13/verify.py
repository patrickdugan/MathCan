"""Verify the frozen input hashes, exact conditional identities and archived metrics."""
from run import *
import csv

def main():
    d=json.load(gzip.open(ROOT/'receipts/run.json.gz')); checks=0
    def check(b):
        nonlocal checks
        assert b, f'check {checks+1} failed'; checks+=1
    def close(a,b,atol=2e-12):check(np.allclose(a,b,rtol=2e-13,atol=atol))
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        h,p=line.split();check(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h)
    for p,h in PINNED.items():
        b=(ROOT.parent/p).read_bytes();check(hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h)
    check(d['base']==BASE);check(d['observables']==OBS);check(d['config']['arms']==list(ARMS));check(d['config']['roots']==ROOTS);check(d['config']['evals']==EVALS);check(d['config']['dt']==DT);check(d['config']['reps']==REPS);check(d['config']['audit_roots']==AUDIT_ROOTS);check(len(d['cases'])==4)
    for k in (2,3,7):
        a,W,w=weights(k);check(a[0]==0 and a[-1]==127);check(np.all(np.diff(a)>0));check(np.all(W>=0));close(W.sum(1),1);close(W[a],np.eye(k));close(w,W.mean(0));close(w.sum(),1)
    u=np.arange(128)
    for arm in ('mirror','halfshift'):
        idx=indices(arm,u);check(np.array_equal(np.sort(idx[:,1]),u));check(np.array_equal(idx[:,0],u));check(np.all(idx[:,0]!=idx[:,1]))
    seeds=set();table=[];maxgap=0.;maxreduce=0.;testevals=0
    for i,(case,c) in enumerate(zip(CASES,d['cases'])):
        check(list(case)==c['case']); n,l,J,t=case; grid=nodes(t,128);check(len(grid)==128);close(grid*DT/t,(u+.5)/128)
        r=c['audit'];check(r['seed']==13000000+i and r['seed'] not in seeds);seeds.add(r['seed']);v=np.asarray(r['values']);U=np.asarray(r['u']);check(v.shape==(AUDIT_ROOTS,128,7));check(np.isfinite(v).all());check(U.shape==(AUDIT_ROOTS,));check(np.all((U>=0)&(U<128)));g=v.mean(1)
        for arm in ARMS:
            # Independent explicit weighted identity: reconstruct each possible U using reduce(),
            # not enumerate_arms(), then sum the 128 equally weighted outputs.
            z=np.stack([reduce(arm,np.full(AUDIT_ROOTS,q),v[np.arange(AUDIT_ROOTS)[:,None],indices(arm,np.full(AUDIT_ROOTS,q))]) for q in u],axis=1)
            gap=float(np.max(np.abs(z.mean(1)-g))); rg=float(np.max(np.abs(z-enumerate_arms(v,arm)))); check(gap<2e-11);check(rg<2e-11);maxgap=max(maxgap,gap);maxreduce=max(maxreduce,rg)
            close(z.var(1).mean(0),r['stats'][arm]['conditional_var']);check(r['stats'][arm]['mean_gap']<2e-11);check(r['stats'][arm]['reduce_gap']<2e-11)
        check(len(c['cohorts'])==2)
        for h,co in enumerate(c['cohorts']):
            check(len(co['rows'])==REPS)
            for q,row in enumerate(co['rows']):
                check(set(row['arms'])==set(ARMS))
                for arm,a in row['arms'].items():
                    seed=13100000+100000*i+10000*h+100*q+ARMS.index(arm);check(a['seed']==seed and seed not in seeds);seeds.add(seed);check(a['roots']==ROOTS[arm]);check(a['evals']==ROOTS[arm]*EVALS[arm]);testevals+=a['evals'];check(a['s']>0)
                    for key in ('y','root_sd','max_abs','eval_max'):
                        check(len(a[key])==7 and np.isfinite(a[key]).all())
                    check(np.all(np.asarray(a['root_sd'])>=0));check(np.all(np.abs(a['y'])<=np.asarray(a['max_abs'])+1e-12))
            s=summary(co['rows'])
            for arm,a in s.items():
                for k,val in a.items():close(val,co['summary'][arm][k])
                table.append(dict(case=i,n=n,lam=l,t=t,cohort=h,arm=arm,eff=a['eff'],trace_eff=a['trace_eff'],max_sd=a['max_sd'],sum_s=a['sum_s'],median_s=a['median_s']))
    # Fresh aligned-node check, plus all-arm harmonic zero.
    c=CASES[0];n,l,J,t=c;x,p,u=draw(n,16,13999999);j,sites,mx,mp=params(n);U=uniform(u)
    for arm in ARMS:
        idx=indices(arm,U); grid=nodes(t,128)[idx];v=call(c,x,p,grid)
        for q in range(grid.shape[1]):
            _,w,_=estimates(x,p,grid[:,q]*DT/t,t,DT,l,J,j,sites,mx,mp,0);close(v[:,q],w[:,0])
        z=reduce(arm,U,call((n,0.,J,t),x,p,grid));check(np.array_equal(z,np.zeros_like(z)))
    gates={}
    for arm in ARMS[1:]:
        es=[co['summary'][arm]['eff'] for c in d['cases'] for co in c['cohorts']];gates[arm]=dict(primary=min(es[:4]),transfer=min(es[4:]),advance=bool(min(es[:4])>=2 and min(es[4:])>=1))
    with (ROOT/'receipts/summary.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=table[0]);w.writeheader();w.writerows(table)
    out=dict(checks=checks,all_passed=True,seeds=len(seeds),test_panels=4*2*REPS*len(ARMS),test_evals=testevals,audit_evals=4*AUDIT_ROOTS*128,max_conditional_gap=maxgap,max_reduction_gap=maxreduce,gates=gates)
    (ROOT/'receipts/verify.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
