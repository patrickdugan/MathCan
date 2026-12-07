"""Replay raw receipts; check seed schedule, allocation, arithmetic and kernel identity."""
import argparse,gzip,json
from pathlib import Path
import numpy as np
import run as R

def verify(rec,direct=False):
    count=0;seen=set()
    def ok(x):
        nonlocal count
        assert x;count+=1
    def close(a,b):ok(np.allclose(a,b,rtol=1e-11,atol=1e-12))
    def compare(a,b):
        if isinstance(a,dict):
            ok(a.keys()==b.keys())
            for k in a:compare(a[k],b[k])
        elif isinstance(a,bool):ok(a==b)
        else:close(a,b)
    def comp(r,s,m,k,raw=False):
        ok(r['seed']==s and s not in seen);seen.add(s);ok(r['m']==m and r['kind']==k);ok(np.isfinite(r['s']) and r['s']>0);ok(np.asarray(r['y']).shape==(7,) and np.isfinite(r['y']).all());ok(np.all(np.abs(r['y'])<=np.asarray(r['max_abs'])+1e-12))
        if raw:
            f,g,v=(np.asarray(r[key]) for key in ('full','local','v'));ok(f.shape==g.shape==v.shape==(m,7));close(f-g,v);close(v.mean(0),r['y']);close(np.abs(v).max(0),r['max_abs'])
    ok(rec['parent']==R.PARENT and rec['pins']==R.PINS);ok(rec['obs']==R.E.OBS);n=rec['reps'];ok(n>=4)
    ids=[c['index'] for c in rec['cases']];ok(ids==rec['requested_cases'][:len(ids)]);ok(len(ids)==len(set(ids)))
    for c in rec['cases']:
        i=c['index'];case=R.CASES[i];ok(tuple(c['case'])==case);fit=c['fit'];cal=fit['allocation'];rows=fit['rows'];offsets={'full':0,'local':0,'residual':0};serial=0
        for _ in range(3):
            for name,k,m in [('full',1,m) for m in (16,32,64,128)]+[('local',0,128),('residual',2,4)]:
                comp(rows[name][offsets[name]],R.seed(i,1,serial),m,k);offsets[name]+=1;serial+=1
        ok(all(len(rows[key])==v for key,v in offsets.items()));expect=R.choose(rows,n)
        for a,q in expect.items():q['fit_s']+=fit['opt_s'];q['pred_s']+=fit['opt_s']/n
        compare(expect,cal);ok(cal['w5r4']['m']==128);ok(len(c['cohorts'])==2);tails=[]
        for h,co in enumerate(c['cohorts']):
            ok(len(co['rows'])==n)
            for j,row in enumerate(co['rows']):
                rot=(h+j)%3;ok(tuple(row)==R.ARMS[rot:]+R.ARMS[:rot])
                for a in R.ARMS:
                    p=row[a];s=R.seed(i,2+h,j*100+16*R.ARMS.index(a));m=cal[a]['m'];blocks=p['blocks'];r=p['residual'];k=0 if a=='w5r4' else 1
                    ok(len(blocks)==(m//32 if a=='block' else 1))
                    for l,b in enumerate(blocks):comp(b,s+l,32 if a=='block' else m,k)
                    ok((r is not None)==(a=='w5r4'))
                    d=np.zeros(7)
                    if r:comp(r,s+8,4,2,True);d=np.asarray(r['y']);tails.extend(r['max_abs'])
                    close(np.mean([b['y'] for b in blocks],0)+d,p['y']);ok(p['s']>=sum(b['s'] for b in blocks)+(r['s'] if r else 0))
            compare(R.metrics(co['rows'],cal),co['summary'])
        close(max(tails),c['max_test_residual']);ok(len(c['audit'])==4)
        for j,a in enumerate(c['audit']):comp(a,R.seed(i,4,j),64,2,True)
        compare(R.audit_summary(c['audit']),c['audit_summary']);compare(R.bootstrap([co['rows'] for co in c['cohorts']],cal,R.seed(i,5,0)),c['bootstrap'])
        close(np.median([r['s'] for r in rows['full'] if r['m']==128])/np.median([r['s'] for r in rows['local']]),c['same128_speedup'])
        if direct:
            a=c['audit'][0];s=a['seed'];v,f,g=R.E.evaluate(case,64,s,5,2);close(v,a['v']);close(f,a['full']);close(g,a['local']);close(R.E.evaluate(case,64,s,5,1)[0],f);close(R.E.evaluate(case,64,s,5,0)[0],g)
    complete=n==R.REPS and set(ids)==set(range(8));ok(rec['complete']==complete)
    large=[c for c in rec['cases'] if c['case'][0]>=129];advance=bool(complete and len(large)==4 and all(v['matched'] and v['eff']>=2 for c in large for h in c['cohorts'] for v in h['summary']['vs'].values()) and all(v['ci'][0]>1 for c in large for v in c['bootstrap'].values()))
    if 'advance' in rec:ok(rec['advance']==advance)
    return dict(checks=count,unique_component_seeds=len(seen),cases=len(ids),complete=complete,advance=advance,direct=direct)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('receipt',type=Path,nargs='?',default=R.ROOT/'receipts/run.json.gz');p.add_argument('--direct',action='store_true');a=p.parse_args();print(json.dumps(verify(json.load(gzip.open(a.receipt,'rt')),a.direct),sort_keys=True))
