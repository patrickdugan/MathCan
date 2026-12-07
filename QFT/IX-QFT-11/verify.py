"""Replay summaries and validate source and sampler invariants on fresh seeds."""
from experiment import *
import hashlib, gzip

def git_sha(path):
    b=path.read_bytes(); return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()

def audit():
    count=0
    def check(p, msg):
        nonlocal count
        assert p,msg
        count+=1
    for filename,sha in [('response.py','97a2db4eb8afc7cf8bea9122ef0765cc386e5d06'),('gym.py','463b2b7821465d4db94889fa58478d1b29d216a1')]:
        check(git_sha(ROOT.parent/'IX-QFT-06'/filename)==sha,filename)
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        sha,p=line.split(); check(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==sha,p)
    p=ROOT/'receipts'/'run.json'; data=json.loads(p.read_text() if p.exists() else gzip.decompress(p.with_suffix('.json.gz').read_bytes()))
    check(data['base']==BASE,'base'); check(data['config']==dict(M=M,REPS=REPS,REF_M=REF_M,REF_REPS=REF_REPS,DT=DT,arms=list(ARMS)),'config')
    check(len(data['cases'])==4,'cases')
    seeds=set(); entries=[]; worst=0.; harmonic=0.; rcdf=0.; meanerr=0.; coverr=0.; gate={a:True for a in ARMS[2:]}
    for i,c in enumerate(data['cases']):
        check(tuple(c['case'])==CASES[i],'case order'); check(len(c['reference'])==REF_REPS,'reference count'); check(len(c['cohorts'])==2,'cohorts')
        rv=np.array([p['y'] for p in c['reference']]); rs=rv.std(0,ddof=1)/np.sqrt(REF_REPS)
        def audit_panel(p,seed,m):
            check(p['seed']==seed and p['seed'] not in seeds,'seed'); seeds.add(seed)
            check(p['m']==m and p['s']>0,'budget')
            for field in ('y','max_abs','top_fraction'):
                check(len(p[field])==7 and np.isfinite(p[field]).all(),field)
            check(np.all(np.abs(p['y'])<=np.array(p['max_abs'])+1e-12),'max response')
            check(np.all((np.array(p['top_fraction'])>=0)&(np.array(p['top_fraction'])<=1+1e-12)),'top fraction')
        for r,p in enumerate(c['reference']): audit_panel(p,9000000+i*1000+r,REF_M)
        for h,co in enumerate(c['cohorts']):
            rows=co['rows']; check(len(rows)==REPS,'reps')
            for r,row in enumerate(rows):
                check(set(row['arms'])==set(ARMS),'arms')
                for a,p in row['arms'].items(): audit_panel(p,2000000+i*100000+h*10000+r*100+ARMS.index(a),M)
            sm=summary(rows,c['reference'])
            for a in ARMS:
                for k,v in sm[a].items(): check(np.allclose(v,co['summary'][a][k],rtol=1e-12,atol=1e-14),k)
                if a in gate: gate[a]&=min(sm[a]['joint_eff'],sm[a]['padded_eff'])>=(2 if i<2 else 1)
                entries.append(dict(case=i,cohort=h,arm=a,ref_max_se=float(rs.max()),**{k:v for k,v in sm[a].items() if not isinstance(v,list)}))
                worst=max(worst,sm[a]['max_standardized_gap'])
    for i,n in enumerate((9,13,17)):
        j,sites,mx,mp=params(n); off=np.arange(n)-j; order=np.argsort(np.abs(off)*2+(off>0));
        for a in ARMS:
            if a=='joint': x,p,u=transformed(n,32768,11000000+i*100+ARMS.index(a),a); d=0
            else: x,p,u,q,d=transformed(n,32768,11000000+i*100+ARMS.index(a),a,True)
            g=np.empty((len(u),2*n)); g[:,0::2]=(x[:,order]-mx[order])*np.sqrt(2);g[:,1::2]=(p[:,order]-mp[order])*np.sqrt(2)
            e=float(np.abs(g.mean(0)).max()); f=float(np.abs(np.cov(g,rowvar=False)-np.eye(2*n)).max())
            meanerr=max(meanerr,e);coverr=max(coverr,f); check(e<.025,'mean');check(f<.04,'covariance')
            if d:
                err=float(np.max(np.abs(chi2.cdf((g[:,:d]**2).sum(1),d)-q)));rcdf=max(rcdf,err);check(err<1e-12,'radial cdf')
            _,v,_=estimates(x[:16],p[:16],u[:16],4.,DT,0.,.4,j,sites,mx,mp,0);z=float(np.abs(v).max());harmonic=max(harmonic,z);check(z==0,'harmonic')
    result=dict(checks=count,unique_seeds=len(seeds),panels=len(seeds)-4*REF_REPS,reference_panels=4*REF_REPS,gate=gate,max_standardized_gap=worst,max_sampler_mean_error=meanerr,max_sampler_covariance_error=coverr,max_radial_cdf_error=rcdf,harmonic_max=harmonic)
    (ROOT/'receipts'/'verify.json').write_text(json.dumps(result,indent=2)+'\n')
    import csv
    with (ROOT/'receipts'/'summary.csv').open('w') as f:
        writer=csv.DictWriter(f,fieldnames=list(entries[0]));writer.writeheader();writer.writerows(entries)
    print(json.dumps(result,indent=2)); return result
if __name__=='__main__': audit()
