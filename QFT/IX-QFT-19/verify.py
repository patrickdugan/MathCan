"""Independent receipt replay and inherited-kernel numerical controls."""
import run as E
import numpy as np, gzip,json,hashlib,math,subprocess,sys,time
from pathlib import Path
from response import estimates,params
ROOT=Path(__file__).resolve().parent
checks=0
max_error=0.
seeds=set()
case_seeds=set()
reused=[]
def ck(x):
    global checks
    assert bool(x),f'check {checks+1}'
    checks+=1
def near(a,b,rtol=1e-11,atol=1e-14):
    a=np.array(a);b=np.array(b);ck(a.shape==b.shape and np.allclose(a,b,rtol=rtol,atol=atol))
def register(s):
    ck(s not in case_seeds);case_seeds.add(s)
    if s in seeds:reused.append(s)
    seeds.add(s)
def compare(a,b):
    if isinstance(a,dict):
        ck(set(a)==set(b))
        for k in a:compare(a[k],b[k])
    elif isinstance(a,(list,tuple)):near(a,b)
    elif isinstance(a,(bool,str,int)):ck(a==b)
    else:near(a,b)
def raw(row,kind,duplicate=False):
    if not duplicate:register(row['seed'])
    v,f,g=[np.array(row[k]) for k in ('v','full','local')];ck(v.shape==(row['m'],7));ck(np.isfinite(v).all());ck(row['s']>0)
    near(v.mean(0),row['y']);near(v, g if kind==0 else f if kind==1 else f-g)
    if kind==0:ck(not f.any())
    if kind==1:ck(not g.any())
    return v,f,g

def verify():
    global max_error
    st=time.perf_counter();E.check_pins();ck((ROOT/'receipts/exit').read_text().strip()=='0');ck(subprocess.run(['sha256sum','-c','frozen.sha256'],cwd=ROOT,check=True,capture_output=True).returncode==0)
    rec=json.load(gzip.open(ROOT/'receipts/run.json.gz'));ck(rec['base']==E.BASE and rec['pins']==E.PINS);ck(len(rec['cases'])==len(E.CASES));ck(rec['config']['reps']==E.REPS)
    root_count=0;jet_count=0;test_panels=0;fit_roots=0;audit_roots=0;all_summary=[]
    for ci,c in enumerate(rec['cases']):
        case_seeds.clear();case=tuple(c['case']);ck(case==E.CASES[ci]);n,l,J,t=case
        fr=c['fit'];cal=fr['summary'];ck(fr['opt_s']>=0)
        for k,rows in fr['rows'].items():
            ck(len(rows)==E.FIT)
            for r in rows:raw(r,1 if k=='mirror' else 0 if k.endswith('_g') else 2);ck(r['m']==E.M);fit_roots+=r['m']
        recomputed=E.fit_summary(fr['rows'])
        for a in E.ARMS:recomputed[a]['fit_s']+=fr['opt_s']
        compare(cal,recomputed)
        for a in E.CVS:
            v=cal[a];vg=np.array(v['vg']);vr=np.array(v['vr']);cg=v['cg'];cr=v['cr'];budget=max(cg+cr,E.TARGET-(v['fit_s']-fr['opt_s'])/E.REPS); feasible=[]
            for g in range(1,129):
                for r in range(1,129):
                    if g*cg+r*cr<=budget+1e-11:feasible.append(float(np.max(np.maximum(vg,1e-24)/g+np.maximum(vr,1e-24)/r)/E.M))
            objective=float(np.max(np.maximum(vg,1e-24)/v['g_blocks']+np.maximum(vr,1e-24)/v['r_blocks'])/E.M)
            ck(feasible and objective<=min(feasible)+1e-13)
        ar=c['audit'];ck(len(ar['rows'])==E.AUDITS)
        for r in ar['rows']:
            ck(r['seed']==r['cv5']['seed']==r['cv7']['seed']);v,f,g=raw(r['cv5'],2);v2,f2,g2=raw(r['cv7'],2,True);near(f,f2);ck(r['cv5']['m']==r['cv7']['m']==E.AM);audit_roots+=E.AM
        compare(ar['summary'],E.audit_summary(ar['rows']))
        for hi,h in enumerate(c['cohorts']):
            ck(len(h['rows'])==E.REPS);arrays={a:[] for a in E.ARMS};times={a:[] for a in E.ARMS}
            for ri,r in enumerate(h['rows']):
                rot=(hi+ri)%len(E.ARMS);ck(r['order']==list(E.ARMS[rot:]+E.ARMS[:rot]));ck(set(r['arms'])==set(E.ARMS))
                for a,v in r['arms'].items():
                    test_panels+=1;q=cal[a];g=v['g_blocks'];z=v['r_blocks'];ck(len(g)==(q['g_blocks'] if a in E.CVS else q['blocks'] if a=='mirror' else 1));ck(len(z)==(q['r_blocks'] if a in E.CVS else 0));gmean=np.mean([b['y'] for b in g],axis=0);rmean=np.mean([b['y'] for b in z],axis=0) if z else np.zeros(7);near(gmean,v['g']);near(rmean,v['res']);near(gmean+rmean,v['y']);ck(v['s']>=sum(b['s'] for b in g+z));arrays[a].append(v['y']);times[a].append(v['s'])
                    for b in g+z:register(b['seed']);ck(b['m']==(q['m'] if a=='single' else E.M));ck(np.isfinite(b['y']).all() and b['s']>0);root_count+=b['m'];jet_count+=2*b['m']*(2 if b in z else 1)
            s=h['summary'];ref=np.array(ar['summary']['mean']);vals={}
            for a in E.ARMS:
                y=np.array(arrays[a]);v=y.var(0,ddof=1);m=((y-ref)**2).mean(0);cost=sum(times[a])+cal[a]['fit_s'];near(v,s[a]['var']);near(m,s[a]['mse']);near(cost,s[a]['total_s']);near(y.mean(0),s[a]['mean']);vals[a]=(v.max(),m.max(),cost,v.sum())
            for a in E.CVS:
                for b in E.BASELINES:
                    va,ma,ca,ta=vals[a];vb,mb,cb,tb=vals[b];q=s[a]['versus'][b];near(q['eff'],vb*cb/(va*ca));near(q['ref_eff'],mb*cb/(ma*ca));near(q['trace_eff'],tb*cb/(ta*ca));near(q['cost_ratio'],cb/ca)
            compare(s,E.summarize(h['rows'],cal,ar['summary']))
        # Fresh full-width reference via the inherited split-map response, and independently assembled local suffix jets.
        x,p,u=E.draw(n,8,19999000+ci);j,sites,mx,mp=params(n);idx=(2*np.minimum((E.K*u).astype(np.int64),E.K-1)+1)*(round(t/E.DT)//(2*E.K));ug=idx*E.DT/t
        _,a,_=estimates(x,p,ug,t,E.DT,l,J,j,sites,mx,mp,0);_,b,_=estimates(x,p,1-ug,t,E.DT,l,J,j,sites,mx,mp,0)
        full=E.calc(x,p,idx,t,l,J,n,1)[0];diff=float(abs(full-(a[:,0]+b[:,0])/2).max());max_error=max(max_error,diff);near(full,(a[:,0]+b[:,0])/2,rtol=1e-10,atol=1e-11)
        for w in (5,7):
            got=E.calc(x,p,idx,t,l,J,w,0)[0];lo=j-w//2;hi=j+w//2+1;expected=[]
            for k in range(len(x)):
                X,pf,dt=E.path(x[k],p[k],t,E.DT,l,J);d=[]
                for q in (idx[k],len(X)-1-idx[k]):
                    d.append(sum(t*l/4*X[q,i]*E.jet(np.ascontiguousarray(X[q:,lo:hi]),np.ascontiguousarray(pf[lo:hi]),dt,l,J,i-lo,j-lo) for i in sites))
                expected.append(np.mean(d,axis=0))
            diff=float(abs(got-expected).max());max_error=max(max_error,diff);near(got,expected,rtol=1e-10,atol=1e-11)
        for w in (5,7,n):
            for kind in (0,1,2):ck(not E.calc(x,p,idx,t,0.,J,w,kind)[0].any())
        # Full window residual and decoupled window residual vanish exactly.
        ck(not E.calc(x,p,idx,t,l,J,n,2)[0].any());near(E.calc(x,p,idx,t,l,0.,5,2)[0],np.zeros((len(x),7)),atol=1e-12)
    compare(rec['gate'],E.gate(rec['cases']))
    ck(sorted(reused)==[19100000+i*100000+j for i in range(4) for j in range(5)])
    result=dict(checks=checks,unique_seeds=len(seeds),cross_case_seed_reuse=sorted(reused),test_panels=test_panels,test_roots=root_count,test_paired_node_evals=jet_count,fit_roots=fit_roots,audit_roots=audit_roots,max_kernel_error=max_error,gate=rec['gate'],elapsed_s=time.perf_counter()-st)
    (ROOT/'receipts/verify.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':verify()
