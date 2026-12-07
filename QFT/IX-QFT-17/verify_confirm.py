"""Replay the independent, post-pilot confirmation receipts."""
from confirm import *
import importlib.util
spec=importlib.util.spec_from_file_location("ixqft17_verify", ROOT/"verify.py")
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)

def main():
    check_pins();v.check((ROOT/'receipts/confirm.exit').read_text().strip()=='0')
    h,f=(ROOT/'confirm.sha256').read_text().split();v.check(f=='confirm.py');v.check(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h)
    data=json.loads(gzip.decompress((ROOT/'receipts/confirm.json.gz').read_bytes()));prior=json.loads(gzip.decompress((ROOT/'receipts/run.json.gz').read_bytes()));seen={r['seed'] for c in prior['cases'] for h in c['cohorts'] for r in h['rows']};count=0;worst={a:dict(speedup=float('inf'),root_max=0.) for a in ARMS2 if a!='full'}
    v.check(data['base']==BASE and data['ids']==list(IDS) and data['arms']==list(ARMS2) and data['m']==M2 and data['reps']==REPS2);v.check(len(data['cases'])==len(IDS))
    for i,c in zip(IDS,data['cases']):
        v.check(c['id']==i and tuple(c['case'])==CASES[i]);v.check(len(c['cohorts'])==2)
        for h,co in enumerate(c['cohorts']):
            rows=co['rows'];v.check(len(rows)==REPS2)
            for k,r in enumerate(rows):
                s=r['seed'];v.check(s==1780000+i*1000+h*100+k and s not in seen);seen.add(s);count+=1;v.check(set(r['order'])==set(ARMS2) and len(r['order'])==len(ARMS2));v.check(set(r['arms'])==set(ARMS2));full=np.array(r['arms']['full']['means']);v.check(full.shape==(M2,7) and np.isfinite(full).all())
                for a in ARMS2:
                    q=r['arms'][a];x=np.array(q['means']);v.check(x.shape==full.shape and np.isfinite(x).all());v.check(q['s']>0 and 0<=q['base_s']<=q['s'])
                    if a!='full':
                        d=full-x;e=r['spatial'][a];v.close(e['root_max'],abs(d).max());v.close(e['panel_max'],abs(d.mean(0)).max());v.close(e['root_by_obs'],abs(d).max(0));v.check(e['point_max']+1e-11>=e['root_max'])
            for a in ARMS2:
                speed=float(np.median([r['arms']['full']['s']/r['arms'][a]['s'] for r in rows]));er=max((r['spatial'][a]['root_max'] for r in rows),default=0.) if a!='full' else 0.;v.close(speed,co['summary'][a]['speedup']);v.close(er,co['summary'][a]['root_max'])
                if a!='full':worst[a]['speedup']=min(worst[a]['speedup'],speed);worst[a]['root_max']=max(worst[a]['root_max'],er)
    v.check(count==24);v.check(worst['force3']['speedup']>=2 and worst['force3']['root_max']<=TOL)
    out=dict(checks=v.C,passed=True,panels=count,roots=count*M2,timed_arms=count*len(ARMS2),worst=worst);(ROOT/'receipts/verify_confirm.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
