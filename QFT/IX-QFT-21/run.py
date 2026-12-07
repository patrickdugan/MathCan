"""IX-QFT-21: fixed asymmetric Sobol scale ladder; CPU only."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,gzip,hashlib,importlib.util,json,platform,resource,sys,time
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
PARENT='35a9614f2c60a5094f56c31d9172b056915433ea'
PINS={'IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1'}
PREFIX='c8a01d10211467144c4b31ed23cfbc2b84fe25a46c1109738fd087d140736e95'
MODES={}
for p,sha in PINS.items():
    b=(ROOT.parent/p).read_bytes();h=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    if h==sha:MODES[p]='full_git_blob'
    elif p=='IX-QFT-19/run.py' and hashlib.sha256(b).hexdigest()==PREFIX:MODES[p]='exact_evaluate_prefix'
    else:raise ValueError('pin mismatch '+p)
spec=importlib.util.spec_from_file_location('ix19',ROOT.parent/'IX-QFT-19/run.py');E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
ARMS=('single','block','w5r4');CASES=[(n,l,J,t) for n in (33,65,129,257) for l,J,t in ((.15,.4,8.),(.20,.48,12.))]
REPS=32;BOOT=2000

def seed(i,phase,k):return 210000000+i*1000000+phase*100000+k

def measure(case,m,s,kind,raw=False):
    st=time.perf_counter();v,f,g=E.evaluate(case,m,s,5,kind);elapsed=time.perf_counter()-st
    assert all(np.isfinite(x).all() for x in (v,f,g))
    r=dict(seed=s,m=m,kind=kind,s=elapsed,y=v.mean(0).tolist(),max_abs=np.abs(v).max(0).tolist())
    if raw:r.update(v=v.tolist(),full=f.tolist(),local=g.tolist())
    return r

def choose(fit,reps):
    full=fit['full'];sizes=np.array([16,32,64,128]);med=np.array([np.median([r['s'] for r in full if r['m']==m]) for m in sizes]);slope=max(1e-8,float(np.polyfit(sizes,med,1)[0]));intercept=max(0.,float(np.mean(med-slope*sizes)))
    cf=sum(r['s'] for r in full);cg=sum(r['s'] for r in fit['local']+fit['residual']);target=float(np.median([r['s'] for r in fit['local']])+np.median([r['s'] for r in fit['residual']])+cg/reps)
    pred=lambda m:intercept+slope*m+cf/reps
    bp=lambda k:k*med[1]+cf/reps
    m=min((2**k for k in range(3,9)),key=lambda m:(abs(pred(m)-target),m));k=min(range(1,9),key=lambda k:(abs(bp(k)-target),k))
    return dict(single=dict(m=m,fit_s=cf,pred_s=pred(m)),block=dict(m=32*k,fit_s=cf,pred_s=bp(k)),w5r4=dict(m=128,fit_s=cg,pred_s=target))

def calibrate(case,i,reps):
    fit={'full':[],'local':[],'residual':[]};serial=0
    for _ in range(3):
        for name,kind,m in [('full',1,m) for m in (16,32,64,128)]+[('local',0,128),('residual',2,4)]:
            fit[name].append(measure(case,m,seed(i,1,serial),kind));serial+=1
    st=time.perf_counter();cal=choose(fit,reps);opt=time.perf_counter()-st
    for q in cal.values():q['fit_s']+=opt;q['pred_s']+=opt/reps
    return dict(rows=fit,allocation=cal,opt_s=opt)

def panel(case,a,q,s):
    st=time.perf_counter();m=q['m'];r=None
    if a=='single':bs=[measure(case,m,s,1)]
    elif a=='block':bs=[measure(case,32,s+k,1) for k in range(m//32)]
    else:bs=[measure(case,128,s,0)];r=measure(case,4,s+8,2,True)
    g=np.mean([b['y'] for b in bs],0);d=np.asarray(r['y']) if r else np.zeros(7)
    return dict(blocks=bs,residual=r,y=(g+d).tolist(),s=time.perf_counter()-st)

def metrics(rows,cal):
    out={}
    for a in ARMS:
        y=np.asarray([r[a]['y'] for r in rows]);v=y.var(0,ddof=1);total=sum(r[a]['s'] for r in rows)+cal[a]['fit_s'];out[a]=dict(mean=y.mean(0).tolist(),var=v.tolist(),max_var=float(v.max()),trace_var=float(v.sum()),cost=total)
    c=out['w5r4'];out['vs']={}
    for a in ARMS[:2]:
        b=out[a];ratio=b['cost']/c['cost'];out['vs'][a]=dict(cost_ratio=ratio,eff=b['max_var']/c['max_var']*ratio,trace_eff=b['trace_var']/c['trace_var']*ratio,matched=bool(.8<=ratio<=1.25))
    return out

def bootstrap(cohorts,cal,s,draws=BOOT):
    rng=np.random.default_rng(s);vs={};cost={};points={};pc={}
    for a in ARMS:
        vv=[];tt=[];pv=[];pt=[]
        for co in cohorts:
            y=np.asarray([r[a]['y'] for r in co]);t=np.asarray([r[a]['s'] for r in co]);n=len(y);ix=rng.integers(0,n,size=(draws,n));vv.append(y[ix].var(1,ddof=1));tt.append(t[ix].sum(1)+cal[a]['fit_s']);pv.append(y.var(0,ddof=1));pt.append(t.sum()+cal[a]['fit_s'])
        vs[a]=np.mean(vv,axis=0).max(1);cost[a]=np.sum(tt,axis=0);points[a]=np.mean(pv,axis=0).max();pc[a]=sum(pt)
    c='w5r4';out={}
    for a in ARMS[:2]:
        vals=vs[a]/np.maximum(vs[c],np.finfo(float).tiny)*cost[a]/cost[c];out[a]=dict(eff=float(points[a]/points[c]*pc[a]/pc[c]),ci=np.quantile(vals,[.025,.975]).tolist())
    return out

def audit_summary(rows):
    f=np.concatenate([r['full'] for r in rows]);d=np.concatenate([r['v'] for r in rows]);g=np.concatenate([r['local'] for r in rows]);v=np.asarray([r['y'] for r in rows]);fp=np.asarray([np.mean(r['full'],0) for r in rows]);return dict(trace_fraction=float(d.var(0,ddof=1).sum()/f.var(0,ddof=1).sum()),mean=d.mean(0).tolist(),se=(v.std(0,ddof=1)/np.sqrt(len(v))).tolist(),full_mean=f.mean(0).tolist(),full_panel_se=(fp.std(0,ddof=1)/np.sqrt(len(v))).tolist(),max_abs=float(np.abs(d).max()),q99_abs=float(np.quantile(np.abs(d),.99)),identity_error=float(np.abs(f-g-d).max()))

def dump(p,obj):
    p.parent.mkdir(exist_ok=True,parents=True);tmp=p.with_suffix('.tmp');data=(json.dumps(obj,separators=(',',':'),allow_nan=False)+'\n').encode()
    with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0) as f:f.write(data)
    tmp.replace(p)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--reps',type=int,default=REPS);ap.add_argument('--cases',type=int,nargs='+',default=list(range(8)));ap.add_argument('--output',type=Path,default=ROOT/'receipts/run.json.gz');args=ap.parse_args();assert args.reps>=4 and len(set(args.cases))==len(args.cases) and all(0<=i<8 for i in args.cases)
    st=time.perf_counter()
    for k in range(3):measure(CASES[0],2,seed(0,0,k),k)
    warm=time.perf_counter()-st;rec=dict(parent=PARENT,pins=PINS,pin_modes=MODES,reps=args.reps,requested_cases=args.cases,obs=E.OBS,platform=platform.platform(),python=sys.version,numpy=np.__version__,warm_s=warm,cases=[])
    for i in args.cases:
        case=CASES[i];fit=calibrate(case,i,args.reps);cal=fit['allocation'];print('fit',i,[(a,q['m'],round(q['pred_s'],4)) for a,q in cal.items()],flush=True)
        cohorts=[]
        for h in range(2):
            rows=[]
            for j in range(args.reps):
                rot=(j+h)%3;row={}
                for a in ARMS[rot:]+ARMS[:rot]:row[a]=panel(case,a,cal[a],seed(i,2+h,j*100+16*ARMS.index(a)))
                rows.append(row)
            sm=metrics(rows,cal);cohorts.append(dict(rows=rows,summary=sm));print('cohort',i,h,sm['vs'],flush=True)
        audit=[measure(case,64,seed(i,4,k),2,True) for k in range(4)];aud=audit_summary(audit);boot=bootstrap([c['rows'] for c in cohorts],cal,seed(i,5,0));allres=[r['w5r4']['residual']['max_abs'] for c in cohorts for r in c['rows']];same128=float(np.median([r['s'] for r in fit['rows']['full'] if r['m']==128])/np.median([r['s'] for r in fit['rows']['local']]));cell=dict(index=i,case=case,fit=fit,cohorts=cohorts,audit=audit,audit_summary=aud,bootstrap=boot,max_test_residual=float(np.max(allres)),same128_speedup=same128);rec['cases'].append(cell);rec['elapsed_s']=time.perf_counter()-st;rec['rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss;rec['complete']=args.reps==REPS and set(args.cases)==set(range(8)) and len(rec['cases'])==8;dump(args.output,rec);print('case',i,'audit',aud['trace_fraction'],'tail',cell['max_test_residual'],'same128',same128,'boot',boot,'elapsed',rec['elapsed_s'],flush=True)
    large=[c for c in rec['cases'] if c['case'][0]>=129];rec['advance']=bool(rec['complete'] and len(large)==4 and all(v['matched'] and v['eff']>=2 for c in large for h in c['cohorts'] for v in h['summary']['vs'].values()) and all(v['ci'][0]>1 for c in large for v in c['bootstrap'].values()));dump(args.output,rec);print('complete',rec['complete'],'advance',rec['advance'],flush=True)
if __name__=='__main__':main()
