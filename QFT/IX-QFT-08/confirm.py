"""Fresh short-time confirmation with the prior optimized forward estimator."""
from experiment import *

def main():
    allrows=[]
    for i in (0,2):
        n,l,J,t=CASES[i];j,sites,mx,mp=params(n); rows=[]; errors=[]
        x,p,u=draw(n,16,42); b,c,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0); bb,cc=solve(x,p,u,t,DT,l,J,j,sites,mx,mp,POLICY,False)
        err=float(max(np.max(abs(bb-b)),np.max(abs(cc-c[:,0])))); assert err<1e-10
        for q,seed in enumerate(range(8600+100*i,8616+100*i)):
            r={'seed':seed}
            for key in (['raw','strat_raw'] if q%2==0 else ['strat_raw','raw']):
                st=time.perf_counter();x,p,u=sample(n,seed,key=='strat_raw');b,c,_=estimates(x,p,u,t,DT,l,J,j,sites,mx,mp,0);r[key]={'corr':c[:,0].mean(0).tolist(),'s':time.perf_counter()-st}
            rows.append(r)
        out={}
        for key in ['raw','strat_raw']:
            a=np.array([r[key]['corr'] for r in rows]);v=a.std(0,ddof=1);out[key]=dict(mean=a.mean(0).tolist(),sd=v.tolist(),max_sd=float(v.max()),median_s=float(np.median([r[key]['s'] for r in rows])))
        out['efficiency']=(out['raw']['max_sd']/out['strat_raw']['max_sd'])**2*out['raw']['median_s']/out['strat_raw']['median_s']
        allrows.append(dict(case=CASES[i],full_horizon_kernel_error=err,rows=rows,summary=out));print(i,err,out['efficiency'],flush=True)
    (R/'confirm.json').write_text(json.dumps(allrows,separators=(',',':'))+'\n')
if __name__=='__main__':main()
