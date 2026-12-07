"""Post-pilot confirmation, frozen before fresh seeds are evaluated."""
from run import *
# Chosen after pilot: challenge long-time cases only, fixed 7/9-mode arms.
M2=8; REPS2=4; IDS=(1,3,5); ARMS2=('full','force3','force4')
def main():
    st=time.perf_counter();check_pins()
    for a in ARMS2:timed(CASES[1],1770000,a,1)
    warm=time.perf_counter()-st;cases=[]
    for i in IDS:
        c=CASES[i];cohorts=[]
        for h in range(2):
            rows=[]
            for k in range(REPS2):
                seed=1780000+i*1000+h*100+k;rot=(i+h+k)%len(ARMS2);order=ARMS2[rot:]+ARMS2[:rot];vs={};q={}
                for a in order:vs[a],q[a]=timed(c,seed,a,M2)
                rows.append(dict(seed=seed,order=list(order),arms=q,spatial={a:err(vs['full'],vs[a]) for a in ARMS2 if a!='full'}))
            s={}
            for a in ARMS2:
                s[a]=dict(speedup=float(np.median([r['arms']['full']['s']/r['arms'][a]['s'] for r in rows])),root_max=max((r['spatial'][a]['root_max'] for r in rows),default=0.) if a!='full' else 0.)
            cohorts.append(dict(rows=rows,summary=s));print(c,h,s,flush=True)
        cases.append(dict(case=c,id=i,cohorts=cohorts))
        d=dict(base=BASE,ids=IDS,m=M2,reps=REPS2,arms=ARMS2,warm_s=warm,elapsed_s=time.perf_counter()-st,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,cases=cases)
        with gzip.GzipFile(filename=str(ROOT/'receipts/confirm.json.gz'),mode='wb',mtime=0) as f:f.write((json.dumps(d,separators=(',',':'),allow_nan=False)+'\n').encode())
if __name__=='__main__':main()
