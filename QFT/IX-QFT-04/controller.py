"""Online empirical radius/step/variance monitor; never certifies quantum error.
Spend cap is stage-count plus wall-budget admission, not a hard real-time guarantee.
"""
from control import *
from scipy.stats import t as student

TOL=.01; BUDGET=1.0; M=512; SEEDS=list(range(8100,8106));RAD=[0,1,2,3,4,6]

def window(n,r):
    j=n//2; lo=max(0,j-r-2);hi=min(n,j+r+3);return lo,hi,np.flatnonzero(abs(np.arange(lo,hi)-j)<=r)

def panels(x,p,u,n,l,J,t,r,dt):
    lo,hi,sites=window(n,r); j=n//2-lo
    return [one(a[:,lo:hi].copy(),b[:,lo:hi].copy(),z,l,J,t,dt,j,sites) for a,b,z in zip(x,p,u)]

def arr(rows,k):return np.array([q[k] for q in rows])
def audit_case(n,l,J,t,skip_rejected_reference=False):
    start=time.perf_counter(); maxw=min(n,17); # only local draws for controller, full reference uses separate paired crop below
    X=[];P=[];U=[]
    for seed in SEEDS:
        a,b,u=draw(maxw,M,seed);X.append(a);P.append(b);U.append(u)
    # center aligned, all candidate windows nested in maxw; for even n<17, center index as defined.
    stages=[];prev=None;choice=None;why='stages_exhausted';prev_cost=0.;
    for r in RAD:
        if time.perf_counter()-start+max(.03,prev_cost*2)>BUDGET:why='budget';break
        st=time.perf_counter();p=panels(X,P,U,maxw,l,J,t,r,.05); v=arr(p,'cv');mean=v.mean(0); sd=v.std(0,ddof=1); raw=arr(p,'raw');
        # two-sided nominal Bonferroni t multiplier, descriptive for finite RQMC scrambles
        k=student.ppf(1-.05/(2*7),len(SEEDS)-1)/np.sqrt(len(SEEDS)); sampling=k*sd
        spatial=np.full(7,np.inf) if prev is None else 4*(abs((v-prev).mean(0))+k*(v-prev).std(0,ddof=1))
        # Factor 4 on last radius change is heuristic; no proven geometric decay.
        full=window(n,r)[1]-window(n,r)[0]==n and len(window(n,r)[2])==n
        if full:spatial=np.zeros(7)
        d=dict(r=r,window=window(n,r)[1]-window(n,r)[0],mean=mean.tolist(),sampling=sampling.tolist(),spatial=[float(z) if np.isfinite(z) else None for z in spatial],seconds=time.perf_counter()-st,raw_sd=float(raw.std(0,ddof=1).max()),cv_sd=float(sd.max()));stages.append(d);prev=v;prev_cost=d['seconds']
        if np.max(sampling+spatial)>TOL:continue
        if time.perf_counter()-start+2.5*prev_cost>BUDGET:why='budget_before_refine';break
        fine=panels(X,P,U,maxw,l,J,t,r,.025);f=arr(fine,'cv'); numerical=2*(abs((f-v).mean(0))+k*(f-v).std(0,ddof=1));sampling=k*f.std(0,ddof=1);d.update(fine=f.mean(0).tolist(),numerical=numerical.tolist(),fine_sampling=sampling.tolist(),estimate=(numerical+sampling+spatial).tolist(),fine_seconds=sum(q['seconds'] for q in fine))
        if np.max(numerical+sampling+spatial)<=TOL:
            choice=f.mean(0);why='leading_only';break
    elapsed=time.perf_counter()-start
    if choice is None and skip_rejected_reference:
        return dict(n=n,l=l,J=J,t=t,stages=stages,choice=None,reason=why,seconds=elapsed,over_budget=elapsed>BUDGET,ref=None,ref_base=None,ref_sd=None,ref_window=None,ref_error=None,paired=[])
    # independent high-radius leading reference: full n for n<=16, local R=6/halo2 for larger
    refn=min(n,17);ref=[]; refbase=[]
    for seed in range(9100,9108):
        x,p,u=draw(refn,2048,seed);q=one(x,p,u,l,J,t,.025,refn//2,np.arange(refn));ref.append(q['cv']);refbase.append(q['cv_base'])
    ref=np.array(ref);base=np.array(refbase).mean(0); rv=ref.mean(0)
    # paired full-chain spatial audit for chosen radius using fresh independent draw (different dimension sampling than controller).
    paired=[]
    if choice is not None:
        r=stages[-1]['r']
        for seed in [9701,9702]:
            x,p,u=draw(n,512,seed); j=n//2;lo,hi,sites=window(n,r);b,c=run(x,p,u,t,.025,l,J,j,np.arange(n)); bb,cc=run(x[:,lo:hi].copy(),p[:,lo:hi].copy(),u,t,.025,l,J,j-lo,sites.astype(np.int64));paired.append(((bb+cc.sum(1))-(b+c.sum(1))).mean(0).tolist())
    return dict(n=n,l=l,J=J,t=t,stages=stages,choice=None if choice is None else choice.tolist(),reason=why,seconds=elapsed,over_budget=elapsed>BUDGET,ref=rv.tolist(),ref_base=base.tolist(),ref_sd=ref.std(0,ddof=1).tolist(),ref_window=refn,ref_error=None if choice is None else float(max(abs(choice-rv))),paired=paired)

def main():
    x,p,u=draw(3,16,1);run(x,p,u,1.,.05,.05,.15,1,np.arange(3));rows=[]
    cases=[(2,.05,.15,2.),(4,.05,.15,4.),(8,.05,.15,4.),(16,.05,.15,2.),(8,.2,.4,2.),(32,.035,.25,3.),(64,.075,.3,3.),(64,.12,.35,5.),(64,.2,.4,8.),(16,.0,.4,4.)]
    for case in cases:
        d=audit_case(*case,skip_rejected_reference=(case==(64,.2,.4,8.)));rows.append(d);(R/'controller.json').write_text(json.dumps(rows,indent=2));print(case,d['reason'],round(d['seconds'],3),d['stages'][-1]['r'] if d['stages'] else None,d['ref_error'],flush=True)
if __name__=='__main__':main()
