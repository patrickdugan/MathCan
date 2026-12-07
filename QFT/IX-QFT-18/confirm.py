"""Post-pilot budget-granularity confirmation, fresh Sobol blocks."""
import run as E
from pathlib import Path
import numpy as np
import time,json,gzip,resource
ROOT=Path(__file__).resolve().parent
SELECT=(0,1); REPS=12; TARGET=.100

def blocks_panel(case,a,m,L,seed):
    st=time.perf_counter();parts=[E.panel(case,a,m,seed+b) for b in range(L)];y=np.array([p['y'] for p in parts]).mean(0);mx=np.array([p['max_abs_root'] for p in parts]).max(0)
    return dict(seed=seed,m=m*L,nodes=parts[0]['nodes'],s=time.perf_counter()-st,y=y.tolist(),max_abs_root=mx.tolist(),blocks=parts)

def calibrate(case,i,orig):
    cal={'rows':{},'counts':{},'blocks':{},'previous_cal_s':{},'block_m':{}}
    for a in E.ARMS:
        m=max(2,orig['counts'][a]//4);cal['block_m'][a]=m;previous=sum(r['s'] for r in orig['rows'][a]);cal['previous_cal_s'][a]=previous
        rows=[blocks_panel(case,a,m,1,18400000+i*10000+E.ARMS.index(a)*100+j*20) for j in range(3)]
        ptime=np.median([r['s'] for r in rows]);own=sum(r['s'] for r in rows)
        L=int(np.clip(round((TARGET-(previous+own)/REPS)/ptime),1,24))
        cal['blocks'][a]=L;cal['counts'][a]=m*L
        # Original timing-only calibration is charged here as well.
        cal['rows'][a]=[dict(seed=r['seed'],s=r['s'],m=r['m'],nodes=r['nodes']) for r in rows]+[dict(seed=None,s=previous,m=0,nodes=0)]
    return cal

def main():
    st=time.perf_counter();E.check_pins()
    main=json.load(gzip.open(ROOT/'receipts/run.json.gz'));assert len(main['cases'])==5
    for a in E.ARMS:blocks_panel(E.CASES[0],a,2,1,18399900+E.ARMS.index(a))
    warm=time.perf_counter()-st;out=[]
    for i in SELECT:
        c=main['cases'][i];case=tuple(c['case']);cal=calibrate(case,i,c['calibration']);print('cal',i,cal['counts'],cal['blocks'],flush=True);cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                order=E.ARMS[(h+r)%4:]+E.ARMS[:(h+r)%4];seed=18500000+i*100000+h*10000+r*100;arms={}
                for a in order:arms[a]=blocks_panel(case,a,cal['block_m'][a],cal['blocks'][a],seed)
                rows.append(dict(seed=seed,order=list(order),arms=arms))
            sm=E.summarize(rows,cal,c['reference']['summary']);cohorts.append(dict(rows=rows,summary=sm));print('confirm',i,h,[(a,[(b,round(v['screen_eff'],3),round(v['ref_eff'],3),round(v['cost_ratio'],3)) for b,v in sm[a]['versus'].items()]) for a in E.CANDIDATES],flush=True)
        out.append(dict(case_index=i,case=case,calibration=cal,cohorts=cohorts))
    result=dict(base=E.BASE,selection=SELECT,reps=REPS,target=TARGET,cases=out,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,main_receipt_sha256=__import__('hashlib').sha256((ROOT/'receipts/run.json.gz').read_bytes()).hexdigest())
    with gzip.GzipFile(filename=str(ROOT/'receipts/confirm.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(result,allow_nan=False,separators=(',',':'))+'\n').encode())
    print('done',result['elapsed_s'],flush=True)
if __name__=='__main__':main()
