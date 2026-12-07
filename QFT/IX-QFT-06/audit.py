from response import *
from scipy.special import roots_hermite
from scipy.stats import t as student

def check_scores():
    n=3;j,sites,mx,mp=params(n); x,p,u=draw(n,16,873); x0=x[3];p0=p[3];s=.8;l=.2;J=.4;X,ps,h=path(x0,p0,s,.025,l,J);xs=X[-1];bx,bp=tangent(X[::-1],-h,l,J,j);sc=score(x0,p0,mx,mp,bx,bp)
    def density(e):
        q=ps.copy();q[j]+=e; rev,pback,_=path(xs,-q,s,.025,l,J);return np.exp(-np.sum((rev[-1]-mx)**2+(-pback-mp)**2)+np.sum((x0-mx)**2+(p0-mp)**2))
    hfd=.001; a,b,c,d,e=[density(k*hfd) for k in [-2,-1,0,1,2]]; fd=np.array([c,(a-8*b+8*d-e)/(12*hfd),(-a+16*b-30*c+16*d-e)/(12*hfd*hfd),(-a+2*b-2*d+e)/(2*hfd**3)])
    rev,pback,_=path(xs,-ps,s,.025,l,J); inv=float(max(np.max(abs(rev[-1]-x0)),np.max(abs(-pback-p0))))
    return dict(score=sc.tolist(),fd=fd.tolist(),max_error=float(max(abs(sc-fd))),inverse_error=inv)

def gh(order,l,t,u):
    j,sites,mx,mp=params(1); q,w=roots_hermite(order); x=(mx[0]+np.repeat(q,order))[:,None];p=(mp[0]+np.tile(q,order))[:,None]; w=np.repeat(w,order)*np.tile(w,order)/np.pi
    b,c,z=estimates(x,p,np.full(len(x),u),t,.025,l,.0,j,sites,mx,mp,-1)
    return dict(order=order,correction=np.einsum('m,mdo->do',w,c).tolist(),zero=(w@z).tolist())

def confirm(n,l,J,t,policy,seeds,m=1024,dt=.025):
    j,sites,mx,mp=params(n);rows=[];policy=np.asarray(policy,dtype=np.int64)
    for seed in seeds:
        st=time.perf_counter();x,p,u=draw(n,m,seed); ds=time.perf_counter()-st; r=dict(seed=seed,draw_s=ds)
        for k,d in [('raw',0),('ibp1',1),('adaptive',4)]:
            st=time.perf_counter();b,c,_=estimates(x,p,u,t,dt,l,J,j,sites,mx,mp,d,policy);elapsed=time.perf_counter()-st;r[k]=dict(corr=c[:,0].mean(0).tolist(),total=(b+c[:,0]).mean(0).tolist(),s=elapsed)
        rows.append(r)
    summ={}
    for k in ['raw','ibp1','adaptive']:
        a=np.array([r[k]['corr'] for r in rows]);b=np.array([r[k]['total'] for r in rows]);summ[k]=dict(corr_mean=a.mean(0).tolist(),corr_sd=a.std(0,ddof=1).tolist(),total_sd=b.std(0,ddof=1).tolist(),cost_s=float(np.median([r[k]['s']+r['draw_s'] for r in rows])))
    a=np.array([r['raw']['corr'] for r in rows]); dif=np.array([r['adaptive']['corr'] for r in rows])-a; mu=dif.mean(0);se=dif.std(0,ddof=1)/np.sqrt(len(rows));interval=(np.abs(mu)<=student.ppf(.975,len(rows)-1)*se)
    print('confirm',n,t,dt,{k:(max(v['corr_sd']),max(v['total_sd']),v['cost_s']) for k,v in summ.items()},'paired 95% includes 0',interval.tolist(),flush=True)
    return dict(n=n,l=l,J=J,t=t,m=m,dt=dt,policy=policy.tolist(),rows=rows,summary=summ,paired_diff=mu.tolist(),paired_se=se.tolist(),paired_95_contains_zero=interval.tolist())
if __name__=='__main__':
    st=time.perf_counter();r=check_scores(); print('score audit',r,flush=True); tests=[]
    for l,t,u in [(.05,2.,.3),(.2,4.,.1),(.2,4.,.8)]:
        a=gh(48,l,t,u);b=gh(96,l,t,u); aa=np.array(a['correction']);bb=np.array(b['correction']); result=dict(l=l,t=t,u=u,coarse=a,fine=b,max_ibp_gap=float(np.max(abs(bb-bb[0]))),max_refine_gap=float(np.max(abs(bb-aa))),max_zero=float(max(abs(np.array(b['zero']))))); tests.append(result);print('GH',l,t,u,result['max_ibp_gap'],result['max_refine_gap'],result['max_zero'],flush=True)
    out=dict(score=r,quadrature=tests,elapsed_s=time.perf_counter()-st);(R/'audit.json').write_text(json.dumps(out,indent=2))
