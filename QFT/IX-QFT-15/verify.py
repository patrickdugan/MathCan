"""Replay archived metrics, then exercise fresh nonlinear/mixed jet controls."""
from run import *
from itertools import permutations

checks=0
def require(condition,label):
    global checks
    checks+=1
    if not condition: raise AssertionError(label)

def close(a,b,rtol=1e-12,atol=1e-12): return np.allclose(a,b,rtol=rtol,atol=atol)

def polynomial_controls():
    # Independent directional expansion of a generic cubic Taylor polynomial
    # after a nonlinear kick or linear drift. Mixed terms are checked through
    # random directions, in addition to coordinate directions.
    rng=np.random.default_rng(1540000); n=3; d=2*n; maxima={a:0. for a in ('dense','symmetric')}
    for case in range(8):
        g=rng.normal(size=d); H=rng.normal(size=(d,d)); H=(H+H.T)/2
        T=rng.normal(size=(d,d,d)); T=sum(T.transpose(p) for p in permutations(range(3)))/6
        x=rng.normal(size=n); h=.025; l=.2; J=.4
        for kind in ('kick','drift'):
            for name,fn in [('dense',kick_back if kind=='kick' else drift),('symmetric',sym_kick if kind=='kick' else sym_drift)]:
                gg=g.copy(); HH=H.copy(); TT=T.copy()
                if kind=='kick': fn(gg,HH,TT,x,h,l,J)
                else: fn(gg,HH,TT,n,h)
                require(close(HH,HH.T),'H symmetry');require(close(TT,TT.transpose(1,0,2)) and close(TT,TT.transpose(2,1,0)),'T symmetry')
                for v in np.vstack((np.eye(d),rng.normal(size=(8,d)))):
                    a=v.copy(); b=np.zeros(d); c=np.zeros(d)
                    if kind=='kick':
                        q=v[:n];a[n:]+=h*(-1-3*l*x*x)*q; a[n+1:]-=h*J*q[:-1];a[n:-1]-=h*J*q[1:]
                        b[n:]=-3*h*l*x*q*q; c[n:]=-h*l*q*q*q
                    else: a[:n]+=h*v[n:]
                    # δy=e*a+e²*b+e³*c. Coefficients of A(δy), multiplied
                    # by 1!,2!,3!, give the directional derivatives.
                    want=np.array([g@a,2*g@b+a@H@a,6*g@c+6*a@H@b+np.einsum('ijk,i,j,k',T,a,a,a)])
                    got=np.array([gg@v,v@HH@v,np.einsum('ijk,i,j,k',TT,v,v,v)])
                    err=float(abs(want-got).max()); maxima[name]=max(maxima[name],err)
                    require(close(want,got,1e-11,1e-11),'mixed cubic chain rule')
    return maxima

def verify():
    r=json.loads((ROOT/'receipts/run.json').read_text()); require(r['base']==BASE and r['pins']==PINS and r['dt']==DT and r['observables']==OBS,'metadata')
    check_pins();require(True,'pinned sources');require((ROOT/'receipts/exit').read_text().strip()=='0','exit code')
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        h,f=line.split();require(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h,'frozen '+f)
    require([tuple(c['case']) for c in r['cases']]==CASES,'cases');require(len(r['cross'])==9,'crosses')
    seeds=set(); counts={'panels':0,'node_observable_comparisons':0,'coordinate_comparisons':0}; maxima={'scaled':0.,'absolute':0.,'coordinate_scaled':0.}
    for c in r['cases']+r['cross']:
        n,l,J,t=c['case']; rows=c['rows']; k=c.get('k',128); iscross='k' in c; m=2 if iscross or n==25 else 4
        require(len(rows)==(3 if iscross else (2 if n==25 else 4)),'row count')
        for j,row in enumerate(rows):
            counts['panels']+=1;counts['node_observable_comparisons']+=2*m*k*7
            require(row['seed'] not in seeds,'seed unique');seeds.add(row['seed']);require(row['k']==k and row['m']==m,'budget')
            require(row['order']==[ARMS[(j+b)%3] for b in range(3)],'rotating order')
            for arm in ARMS:
                a=row['arms'][arm];require(a['s']>0 and np.isfinite(a['s']),'runtime');require(np.array(a['means']).shape==(m,7),'mean shape');require(np.isfinite(a['means']).all() and np.isfinite(a['max_abs']).all(),'finite');require(np.all(np.abs(a['means'])<=np.array(a['max_abs'])+1e-12),'mean bound')
                if arm=='forward': continue
                err=row['errors'][arm];require(err['scaled']<=1e-9 and err['max_abs']<=1e-9,'pointwise error screen');require(close(err['max_abs'],max(err['per_observable'])),'max replay');require(np.max(np.abs(np.array(a['means'])-np.array(row['arms']['forward']['means'])))<=err['max_abs']+1e-12,'mean difference screen');maxima['scaled']=max(maxima['scaled'],err['scaled']);maxima['absolute']=max(maxima['absolute'],err['max_abs'])
        for arm in ARMS[1:]:
            want=np.median([row['arms']['forward']['s']/row['arms'][arm]['s'] for row in rows]);require(close(want,c['ratio'][arm]),'ratio replay')
        if not iscross:
            a=c['audit'];require(a['seed'] not in seeds,'audit seed');seeds.add(a['seed']);d=2*n
            require(a['tensor_bytes']==8*(d+d*d+d*d*d),'tensor storage');require(a['trajectory_bytes']==8*(round(t/DT)+1)*n,'path storage');require(a['coord_comparisons']==130*min(n,5)*6,'coordinate count');counts['coordinate_comparisons']+=2*a['coord_comparisons']
            for arm,v in a['coords'].items():
                require(v['coord_scaled']<=1e-9 and v['coord_max']<=1e-9,'coordinate audit');require(close(v['coord_max'],max(v['by_order'])),'coordinate max');maxima['coordinate_scaled']=max(maxima['coordinate_scaled'],v['coord_scaled'])
            require(a['legacy']['max_abs']==0.,'legacy equality');require(all(v==0. for v in a['harmonic'].values()),'harmonic zero')
    require(counts['panels']==53 and len(seeds)==60,'total panels/seeds');require(r['gate']=={a:all(c['ratio'][a]>=2 for c in r['cases'][:4]) for a in ARMS[1:]},'gate replay')
    # Independent new roots and sparse nodes, including both endpoints.
    fresh=0;fresh_max=0.
    for i,case in enumerate(CASES[:6]):
        n,l,J,t=case; j,sites,*_=params(n);x,p,_=draw(n,2,1541000+i);idx=np.r_[0,nodes(t,16),round(t/DT)].astype(np.int64)
        f=forward(x,p,t,DT,l,J,j,sites,idx)
        for fn in FUNS[1:]:
            a=fn(x,p,t,DT,l,J,j,sites,idx);v=compare(f,a);require(v['scaled']<=1e-9 and v['max_abs']<=1e-9,'fresh sparse/endpoints');fresh+=a.size;fresh_max=max(fresh_max,v['max_abs'])
    poly=polynomial_controls()
    out={'checks':checks,'status':'PASS','counts':counts,'seeds':len(seeds),'maxima':maxima,'fresh_comparisons':fresh,'fresh_max_abs':fresh_max,'polynomial_max_abs':poly,'gate':r['gate']}
    (ROOT/'receipts/verify.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':verify()
