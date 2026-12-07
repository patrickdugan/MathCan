"""Independent scrambled Sobol cross-check of late-time strong coupling."""
from run import *
def arm(power,seed,dt):
    u=qmc.Sobol(2,scramble=True,seed=seed).random_base2(power); z=ndtri(u)/np.sqrt(2)
    x=z[:,0]+1.5;p=z[:,1]+.5; f=x+.8*x*x*x;rows=[];start=0
    for t in TIMES:
        for _ in range(start,round(t/dt)):
            p-=.5*dt*f;x+=dt*p;f=x+.8*x*x*x;p-=.5*dt*f
        start=round(t/dt)
        v={name:complex(np.mean((x if side=='x' else p)**k)/scale) for name,j,side,k,scale in specs(1)}
        for name,k,l in chars(1):v[name]=complex(np.mean(np.exp(1j*(k[0]*x+l[0]*p))))
        rows.append(v)
    return rows
if __name__=='__main__':
    start=time.perf_counter(); a=arm(17,7301,.005);b=arm(18,7302,.0025);q,_=quantum(1,.8,0.,768,.0025);rows=[]
    for t,u,v,(w,diag) in zip(TIMES,a,b,q):
        gaps={k:abs(v[k]-w[k]) for k in v};key=max(gaps,key=gaps.get)
        rows.append({'time':t,'max_gap':gaps[key],'worst':key,'max_qmc_refinement':max(abs(v[k]-u[k]) for k in v),'worst_qmc_refinement':abs(v[key]-u[key]),'negative_mass':diag['negative_mass']})
    r={'cases':rows,'arms':[{'power':17,'seed':7301,'dt':.005},{'power':18,'seed':7302,'dt':.0025}],'elapsed_s':time.perf_counter()-start,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (Path(__file__).parent/'receipts'/'qmc_check.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
