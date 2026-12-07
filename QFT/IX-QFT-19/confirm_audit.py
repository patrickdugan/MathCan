"""Independent post-pilot residual audit with globally disjoint seeds."""
import run as E
import numpy as np,json,gzip,time,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def main():
    E.check_pins();st=time.perf_counter();old=json.load(gzip.open(ROOT/'receipts/run.json.gz'));checks=0;cases=[];seeds=set()
    for c in old['cases']:
        for rows in c['fit']['rows'].values():seeds.update(r['seed'] for r in rows)
        seeds.update(r['seed'] for r in c['audit']['rows'])
        for h in c['cohorts']:
            for row in h['rows']:
                for arm in row['arms'].values():seeds.update(b['seed'] for b in arm['g_blocks']+arm['r_blocks'])
    for i,case in enumerate(E.CASES):
        rows=[]
        for k in range(4):
            seed=30000000+i*10000+k;assert seed not in seeds;seeds.add(seed);checks+=1
            p=E.block(case,128,seed,5,2,True);q=E.block(case,128,seed,7,2,True);f=np.array(p['full']);g5=np.array(p['local']);g7=np.array(q['local']);assert np.array_equal(f,q['full']);checks+=1
            for r in (p,q):assert np.array_equal(np.array(r['v']),np.array(r['full'])-np.array(r['local']));checks+=1
            rows.append(dict(seed=seed,cv5=p,cv7=q))
        summary=E.audit_summary(rows);cases.append(dict(case=case,rows=rows,summary=summary));print('confirm',i,[(a,summary['cvs'][a]['trace_ratio'],summary['cvs'][a]['max_abs']) for a in E.CVS],flush=True)
    record=dict(base=E.BASE,checks=checks,cases=cases,old_sha256=hashlib.sha256((ROOT/'receipts/run.json.gz').read_bytes()).hexdigest(),elapsed_s=time.perf_counter()-st)
    with gzip.GzipFile(filename=str(ROOT/'receipts/confirm_audit.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(record,allow_nan=False,separators=(',',':'))+'\n').encode())
    print('checks',checks,'elapsed',record['elapsed_s'])
if __name__=='__main__':main()
