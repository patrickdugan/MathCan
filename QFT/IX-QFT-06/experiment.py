from response import *
import platform
CASES=[(9,.05,.15,4.),(9,.2,.4,4.),(13,.2,.4,8.)]
TRAIN=range(6100,6106); TEST=range(6200,6216); M=1024; DT=.025

def case(n,l,J,t):
    j,sites,mx,mp=params(n); train=[]; st=time.perf_counter(); bins=8; moments=np.zeros((bins,4)); counts=np.zeros(bins); rows=[]
    for seed in TRAIN:
        x,p,u=draw(n,M,seed); b,c,z=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,-1)
        for k in range(bins):
            mask=(u>=k/bins)&(u<(k+1)/bins); moments[k]+=(c[mask,: ,4]**2).sum(0); counts[k]+=mask.sum()
        train.append(dict(seed=seed,means=c.mean(0).tolist()))
    train_s=time.perf_counter()-st
    # Choose using p^3 conditional second moment; 20% penalty for two-sided derivatives.
    policy=np.argmin(moments*np.array([1.,1.2,1.2,1.]),axis=1).astype(np.int64)
    print('case',n,l,t,'policy',policy,'train',train_s,flush=True)
    for seed in TEST:
        start=time.perf_counter();x,p,u=draw(n,M,seed); draw_s=time.perf_counter()-start
        start=time.perf_counter();b,c,z=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,-1); all_s=time.perf_counter()-start
        r=dict(seed=seed,draw_s=draw_s,all_s=all_s,base=b.mean(0).tolist(),all_corr=c.mean(0).tolist(),zero=z.mean(0).tolist());
        for name,mode in [('raw',0),('ibp1',1),('adaptive',4)]:
            start=time.perf_counter();bb,cc,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,mode,policy); elapsed=time.perf_counter()-start
            r[name]=dict(corr=cc[:,0].mean(0).tolist(),total=(bb+cc[:,0]).mean(0).tolist(),s=elapsed)
            if mode==0: assert np.max(abs(cc[:,0]-c[:,0]))<1e-10
        # 4 balanced, randomized insertion time strata with shared initial points. Same 1024 path evaluations.
        start=time.perf_counter();xx,pp,uu=draw(n,M//4,seed+10000);xx=np.tile(xx,(4,1));pp=np.tile(pp,(4,1));uu=(np.tile(uu,4)+np.repeat(np.arange(4),M//4))/4; ds=time.perf_counter()-start
        for name,mode in [('stratified',0),('stratified_adaptive',4)]:
            start=time.perf_counter();bb,cc,_=estimates(xx,pp,uu,t,DT,l,J,j,sites,mx,mp,mode,policy); elapsed=time.perf_counter()-start
            r[name]=dict(corr=cc[:,0].mean(0).tolist(),total=(bb+cc[:,0]).mean(0).tolist(),s=elapsed,draw_s=ds)
        rows.append(r)
    keys=['raw','ibp1','adaptive','stratified','stratified_adaptive']; summary={}
    for k in keys:
        a=np.array([r[k]['corr'] for r in rows]); b=np.array([r[k]['total'] for r in rows]); cost=np.median([r[k]['s']+r[k].get('draw_s',r['draw_s']) for r in rows]); summary[k]=dict(corr_mean=a.mean(0).tolist(),corr_sd=a.std(0,ddof=1).tolist(),total_mean=b.mean(0).tolist(),total_sd=b.std(0,ddof=1).tolist(),cost_s=float(cost))
    print('summary', {k:(max(v['corr_sd']),max(v['total_sd']),v['cost_s']) for k,v in summary.items()},flush=True)
    return dict(n=n,l=l,J=J,t=t,m=M,dt=DT,sites=sites.tolist(),policy=policy.tolist(),training_s=train_s,training=train,conditional_second_moments=(moments/counts[:,None]).tolist(),rows=rows,summary=summary)
if __name__=='__main__':
    st=time.perf_counter();j,sites,mx,mp=params(3);x,p,u=draw(3,16,42);estimates(x,p,u,1.,DT,.2,.4,j,sites,mx,mp,-1);estimates(x,p,u,1.,DT,.2,.4,j,sites,mx,mp,4,np.zeros(8,dtype=np.int64));warm=time.perf_counter()-st
    out=[]
    for c in CASES:
        out.append(case(*c));(R/'main.json').write_text(json.dumps(dict(cases=out,observables=OBS,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),train=list(TRAIN),test=list(TEST)),indent=2))
