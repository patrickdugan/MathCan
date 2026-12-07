from hartree import *
from control import harmonic
from tebd import mps
from scipy.stats import t as student

def main():
    rows=[];start=time.perf_counter()
    # Matched finite-chain model; complete insertion set for n<=4, local at n>=8.
    for n,t in [(2,2.),(4,4.),(8,4.),(16,2.)]:
        l=.05;J=.15;j=n//2;sites=np.flatnonzero(abs(np.arange(n)-j)<=2)
        ss=time.perf_counter();g=Gaussian(n,l,J,j,t);ge=g.expectation(sites);setup=time.perf_counter()-ss
        seq=[]
        for seed in range(5500,5508):
            st=time.perf_counter();x,p,u=draw(n,2048,seed);b,c=run(x,p,u,t,.0125,l,J,j,sites);z=(b+c.sum(1)).mean(0);raw_s=time.perf_counter()-st
            st=time.perf_counter();a,ar=g.evaluate(x,p,u,sites);cv=z-(a+ar).mean(0)+g.eo+ge;cv_s=time.perf_counter()-st
            seq.append(dict(seed=seed,base=b.mean(0).tolist(),raw=z.tolist(),cv=cv.tolist(),raw_s=raw_s,cv_s=cv_s))
        # Fresh reference at previously refined Fock cutoff. Archived d16,d20 data diagnose cutoff changes, not rigorous bounds.
        q=mps(n,20,l,J,t,.025,24); q0=next(a for a in json.load(open(R/'ix04_tebd_refine.json')) if a['n']==n and a['d']==20)
        errs={}; sd={}; times={}
        for k in ['base','raw','cv']:
            a=np.array([r[k] for r in seq]);errs[k]=float(np.max(abs(a.mean(0)-q['values'])));sd[k]=float(np.max(a.std(0,ddof=1)/np.sqrt(len(a))))
        errs['gaussian_only']=float(np.max(abs(g.eo-q['values'])));errs['gaussian_plus_proxy']=float(np.max(abs(g.eo+ge-q['values'])))
        row=dict(n=n,l=l,J=J,t=t,m=2048,sites=sites.tolist(),dt=.0125,setup_s=setup,rows=seq,reference=q,archived_replay_gap=float(np.max(abs(np.array(q['values'])-q0['values']))),max_error=errs,max_sem=sd,raw_total_s=sum(r['raw_s'] for r in seq),cv_total_s=setup+sum(r['raw_s']+r['cv_s'] for r in seq))
        rows.append(row);(R/'quantum_compare.json').write_text(json.dumps(dict(rows=rows,elapsed_s=time.perf_counter()-start),indent=2));print(n,t,errs,sd,'runtime',row['raw_total_s'],row['cv_total_s'],q['seconds'],flush=True)
if __name__=='__main__':main()
