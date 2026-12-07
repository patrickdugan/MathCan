"""Training-free derivative balancing and time stratification; CPU only."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'IX-QFT-06'))
from response import *
M=512; DT=.025; BINS=8
CASES=[(9,.2,.4,4.),(13,.2,.4,8.),(13,.15,.4,4.),(17,.15,.4,8.)]
ARMS=['raw','balanced','strat_raw','strat_balanced']
SEEDS=[list(range(8100+100*i,8112+100*i)) for i in range(4)]
POLICY=np.array([min(range(4),key=lambda k:max(k*(b+.5)/BINS,(3-k)*(1-(b+.5)/BINS))) for b in range(BINS)],dtype=np.int64)
R=Path(__file__).parent/'receipts'; R.mkdir(exist_ok=True)
@njit(cache=True)
def partial(X,h,l,J,i,order):
    n=X.shape[1]; dx=np.zeros((3,n)); dp=np.zeros((3,n))
    if order==0:return dx,dp
    dp[0,i]=1.
    for step in range(len(X)-1):
        for phase in range(2):
            x=X[step+phase]
            for k in range(n):
                a=dx[0,k]; b=dx[1,k]; f1=-1-3*l*x[k]**2; f2=-6*l*x[k]; f3=-6*l
                for r in range(order):
                    v=f1*dx[r,k]
                    if k>0:v-=J*dx[r,k-1]
                    if k<n-1:v-=J*dx[r,k+1]
                    if r==1:v+=f2*a*a
                    if r==2:v+=3*f2*a*b+f3*a*a*a
                    dp[r,k]+=h/2*v
            if phase==0:
                for r in range(order):
                    for k in range(n):dx[r,k]+=h*dp[r,k]
    return dx,dp
@njit(cache=True)
def solve(x0,p0,u,t,dt,l,J,j,sites,mx,mp,policy,balanced):
    m=len(u); base=np.zeros((m,7)); out=np.zeros((m,7))
    for k in range(m):
        X,ps,h1=path(x0[k],p0[k],t*u[k],dt,l,J); xs=X[-1]
        Y,pf,h2=path(xs,ps,t*(1-u[k]),dt,l,J); base[k]=obs(Y[-1,j],pf[j])
        d=policy[min(len(policy)-1,int(u[k]*len(policy)))] if balanced else 0
        for i in sites:
            fac=t*l/4*xs[i]; fwd=3-d
            if fwd:
                dx,dp=partial(Y,h2,l,J,i,fwd); a=derivatives(Y[-1,j],pf[j],dx,dp,j)[fwd]
            else:a=base[k]
            if d:
                bx,bp=partial(X[::-1],-h1,l,J,i,d); sc=score(x0[k],p0[k],mx,mp,bx,bp)[d]
            else:sc=1.
            out[k]+=fac*((-1.)**d)*sc*a
    return base,out
def sample(n,seed,strat):
    if not strat:return draw(n,M,seed)
    panels=[draw(n,M//BINS,seed*BINS+b+100000) for b in range(BINS)]
    return (np.concatenate([a[0] for a in panels]),np.concatenate([a[1] for a in panels]),np.concatenate([(a[2]+b)/BINS for b,a in enumerate(panels)]))
def summary(rows):
    out={}
    for arm in ARMS:
        a=np.array([r[arm]['corr'] for r in rows]); v=a.std(0,ddof=1); s=float(np.median([r[arm]['s'] for r in rows])); out[arm]=dict(mean=a.mean(0).tolist(),sd=v.tolist(),max_sd=float(v.max()),median_s=s)
    baseline=out['raw']['max_sd']**2*out['raw']['median_s']
    for a in out.values():a['efficiency']=baseline/(a['max_sd']**2*a['median_s'])
    return out
def run(i):
    n,l,J,t=CASES[i]; j,sites,mx,mp=params(n)
    x,p,u=draw(n,16,42); start=time.perf_counter(); errors=[]
    b,c,_=estimates(x,p,u,.5,DT,l,J,j,sites,mx,mp,-1)
    for k in range(4):
        bb,cc=solve(x,p,u,.5,DT,l,J,j,sites,mx,mp,np.full(BINS,k,dtype=np.int64),True)
        errors.append(float(max(np.max(abs(bb-b)),np.max(abs(cc-c[:,k])))))
    assert max(errors)<1e-10,errors
    warm=time.perf_counter()-start; start=time.perf_counter(); rows=[]
    for idx,seed in enumerate(SEEDS[i]):
        row={'seed':seed}
        for a in ARMS[idx%4:]+ARMS[:idx%4]:
            st=time.perf_counter(); x,p,u=sample(n,seed,a.startswith('strat')); bb,cc=solve(x,p,u,t,DT,l,J,j,sites,mx,mp,POLICY,a.endswith('balanced')); elapsed=time.perf_counter()-st
            row[a]=dict(corr=cc.mean(0).tolist(),s=elapsed)
        rows.append(row)
    d=dict(case=CASES[i],m=M,dt=DT,policy=POLICY.tolist(),seeds=SEEDS[i],observables=OBS,gate_errors=errors,warmup_s=warm,elapsed_s=time.perf_counter()-start,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,rows=rows,summary=summary(rows))
    (R/f'case{i}.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(i,CASES[i],POLICY.tolist(),{a:(round(v['max_sd'],7),round(v['median_s'],5),round(v['efficiency'],4)) for a,v in d['summary'].items()},flush=True)
if __name__=='__main__':
    for i in map(int,sys.argv[1:] or range(4)):run(i)
