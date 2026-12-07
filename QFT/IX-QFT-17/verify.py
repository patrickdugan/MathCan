"""Independent receipt replay plus fresh explicit forced-map checks."""
from run import *
import csv, mpmath as mp
C=0
def check(q):
    global C
    assert bool(q),f'check {C+1} failed';C+=1

def close(a,b,tol=2e-12):check(np.allclose(a,b,rtol=tol,atol=tol))

def explicit(case,x,p,r,q,i,delta=0.,mp_mode=False,return_path=False):
    # Independent local map: boundary force supplied at each half-kick.
    n,l,J,t=case;X,P,h=prepare(x[None,:],p[None,:],t,DT,l,J);X=X[0];P=P[0];steps=len(X)-1
    lo,hi,j,sites=limits(n,r);f=lambda v,k:-v[k]-l*v[k]**3-J*((v[k-1] if k else 0.)+(v[k+1] if k+1<len(v) else 0.))
    if q==steps:pv=P[lo:hi].copy()
    else:pv=(X[q+1,lo:hi]-X[q,lo:hi])/h-h/2*np.array([f(X[q],k) for k in range(lo,hi)])
    cv=mp.mpf if mp_mode else float;v=list(map(cv,X[q,lo:hi]));w=list(map(cv,pv));w[i]+=delta
    ll,jj,hh=cv(l),cv(J),cv(h)
    def ff(a,k):
        return [-z-ll*z**3-jj*((a[b-1] if b else cv(X[k,lo-1]) if lo else cv(0))+(a[b+1] if b+1<len(a) else cv(X[k,hi]) if hi<n else cv(0))) for b,z in enumerate(a)]
    err=0.
    for k in range(q,steps):
        w=[u+hh*z/2 for u,z in zip(w,ff(v,k))];v=[a+hh*b for a,b in zip(v,w)];w=[u+hh*z/2 for u,z in zip(w,ff(v,k+1))]
        if return_path:err=max(err,float(np.max(abs(np.array(v,float)-X[k+1,lo:hi]))))
    return (err,float(np.max(abs(np.array(w,float)-P[lo:hi])))) if return_path else (v[j],w[j])

def fresh():
    scaled=0.; absolute=0.; point_count=0; exact=0.; crop_control=0.; harmonic=0.
    for k,c in enumerate(CASES):
        n,l,J,t=c;x,p,_=draw(n,2,1790000+k);pr=prepare(x,p,t,DT,l,J);S=round(t/DT);idx=np.array([0,1,S//4,S//2,S-1,S],np.int64)
        for r in (2,3,4,6):
            a,w=forced(c,pr,r,idx,True);b,_=forced(c,pr,r,idx,False);d=abs(a-b);e=float((d/np.maximum(1,abs(b))).max());check(e<1e-10);scaled=max(scaled,e);absolute=max(absolute,float(d.max()));point_count+=a.size
        a,_=forced(c,pr,n//2,idx,False);b=forward(x,p,t,DT,l,J,n//2,np.arange(n//2-2,n//2+3),idx);e=float(abs(a-b).max());exact=max(exact,e);check(e<1e-10)
        cc=(n,l,0.,t);pr=prepare(x,p,t,DT,l,0.);a,_=forced(cc,pr,2,idx,False);b,_=cropped(cc,x,p,2,idx);e=float(abs(a-b).max());crop_control=max(crop_control,e);check(e<1e-10)
        cc=(n,0.,J,t);pr=prepare(x,p,t,DT,0.,J);a,_=forced(cc,pr,2,idx,True);e=float(abs(a).max());harmonic=max(harmonic,e);check(e==0.)
    # High precision independent perturbation of explicitly forced map.
    mp.mp.dps=55;c=(9,.2,.4,1.);n,l,J,t=c;x,p,_=draw(n,1,1799999);pr=prepare(x,p,t,DT,l,J);X,P,h=pr;lo,hi,j,sites=limits(n,2);idx=np.array([0,17,41,63],np.int64);coords=sweep(np.ascontiguousarray(X[0,:,lo:hi]),h,l,J,j,sites,idx)
    base_err=0.; fd_err=0.; fd_count=0
    for b,q in enumerate(idx):
        v=explicit(c,x[0],p[0],2,int(q),2,return_path=True);base_err=max(base_err,*v);check(max(v)<1e-12)
        for i in (0,2,4):
            for z in (0,1):
                ref=float(mp.diff(lambda d:explicit(c,x[0],p[0],2,int(q),i,d,True)[z],mp.mpf(0),3));got=coords[b,i,z,2];e=abs(ref-got);fd_err=max(fd_err,e);fd_count+=1;check(e<2e-10*max(1,abs(ref)))
    return dict(sparse_point_count=point_count,max_scaled=scaled,max_abs=absolute,full_window_error=exact,uncoupled_crop_error=crop_control,harmonic_error=harmonic,explicit_path_error=base_err,mp_third_count=fd_count,mp_third_max_abs=fd_err)

def audit():
    check_pins();check((ROOT/'receipts/exit').read_text().strip()=='0')
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        h,f=line.split();check(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h)
    data=json.loads(gzip.decompress((ROOT/'receipts/run.json.gz').read_bytes()));check(data['base']==BASE);check(data['pins']==PINS);check(data['obs']==OBS);check(len(data['cases'])==len(CASES));check(data['config']['arms']==list(ARMS));seeds=set();csvrows=[];false=0;reasons={};decomp=0.;primary={a:True for a in ARMS if a!='full'}
    for i,(c,record) in enumerate(zip(CASES,data['cases'])):
        check(tuple(record['case'])==c);check(len(record['cohorts'])==2)
        for h,co in enumerate(record['cohorts']):
            rows=co['rows'];check(len(rows)==REPS)
            for k,row in enumerate(rows):
                seed=row['seed'];check(seed==1710000+10000*i+1000*h+k and seed not in seeds);seeds.add(seed);check(set(row['order'])==set(ARMS));check(set(row['arms'])==set(ARMS));check(len(row['order'])==len(ARMS));full=np.array(row['arms']['full']['means']);check(full.shape==(M,7))
                for a in ARMS:
                    q=row['arms'][a];v=np.array(q['means']);check(v.shape==full.shape and np.isfinite(v).all());check(q['s']>0 and 0<=q['base_s']<=q['s']);check(len(q['max_abs'])==7)
                    if a!='full':
                        d=full-v;e=row['spatial'][a];close(e['root_max'],abs(d).max());close(e['panel_max'],abs(d.mean(0)).max());close(e['root_by_obs'],abs(d).max(0));check(e['point_max']+1e-11>=e['root_max']);check(e['point_scaled']>=0.)
                        if a!='adapt':check(q['w']==min(c[0],2*int(a[-1])+1))
                for r in RADII:
                    f=np.array(row['arms'][f'force{r}']['means']);b=np.array(row['arms'][f'crop{r}']['means']);e=row['path_effect'][str(r)];close(e['root_max'],abs(f-b).max());close(e['panel_max'],abs((f-b).mean(0)).max());close(e['root_by_obs'],abs(f-b).max(0));decomp=max(decomp,float(abs((b-full)-((b-f)+(f-full))).max()))
                q=row['arms']['adapt'];used=[];screens=[];prev=None;reason='fallback';v=full
                for r in (3,4,6,8):
                    a=row['arms'][f'force{r}'];w=a['w'];g=np.array(a['means']);used.append(w)
                    if w==c[0]:reason='exact';v=g;break
                    if prev is not None:
                        gap=float(abs(g-prev).max());screens.append(gap)
                        if gap<=TOL/2:reason='screen';v=g;break
                    prev=g
                if reason=='fallback':used.append(c[0])
                check(q['used']==used and q['reason']==reason and q['w']==used[-1]);close(q['screens'],screens);close(q['means'],v);reasons[reason]=reasons.get(reason,0)+1;false+=int(row['spatial']['adapt']['root_max']>TOL)
            for a in ARMS:
                y=np.array([np.mean(r['arms'][a]['means'],axis=0) for r in rows]);s=np.array([r['arms'][a]['s'] for r in rows]);f=np.array([r['arms']['full']['s'] for r in rows]);base=np.array([r['arms'][a]['base_s'] for r in rows]);sm=co['summary'][a]
                for key,val in [('median_s',np.median(s)),('speedup',np.median(f/s)),('base_fraction',np.median(base/s)),('max_sd',y.std(0,ddof=1).max()),('root_max',max((r['spatial'][a]['root_max'] for r in rows),default=0) if a!='full' else 0.),('panel_max',max((r['spatial'][a]['panel_max'] for r in rows),default=0) if a!='full' else 0.)]:close(sm[key],val)
                if i<4 and a!='full':primary[a]&=bool(sm['speedup']>=2 and sm['root_max']<=TOL)
                csvrows.append(dict(n=c[0],lam=c[1],J=c[2],t=c[3],cohort=h,arm=a,**sm))
    check(len(seeds)==48);check(sum(reasons.values())==48);check(decomp<1e-12)
    f=fresh();r=dict(checks=C,passed=True,panels=len(seeds),timed_arms=len(seeds)*len(ARMS),roots=len(seeds)*M,adapt_reasons=reasons,adapt_screen_failures=false,primary_gate=primary,signed_decomposition_error=decomp,fresh=f)
    with (ROOT/'receipts/summary.csv').open('w',newline='') as w:
        wr=csv.DictWriter(w,fieldnames=list(csvrows[0]));wr.writeheader();wr.writerows(csvrows)
    (ROOT/'receipts/verify.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
if __name__=='__main__':audit()
