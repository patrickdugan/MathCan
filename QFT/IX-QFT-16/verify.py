"""Independent receipt replay and fresh pointwise window controls."""
from run import *
from collections import Counter
import gzip
from backward import sweep, path
from response import tangent

def main():
    count=0
    def check(v,msg):
        nonlocal count
        assert bool(v),msg
        count+=1
    def close(a,b,msg): check(np.allclose(a,b,rtol=1e-11,atol=1e-13),msg)
    check_pins();check(True,'pins')
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        h,f=line.split();check(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h,f)
    raw=ROOT/'receipts/run.json'; d=json.loads(raw.read_bytes() if raw.exists() else gzip.decompress((ROOT/'receipts/run.json.gz').read_bytes()));check(d['base']==BASE,'parent');check(d['pins']==PINS,'pins');check(d['config']==dict(dt=DT,k=K,m=M,reps=REPS,tol=TOL,radii=list(RADII)),'config');check(len(d['cases'])==len(CASES),'cases')
    seeds=set(); max_num=0.; max_root=0.; choices=Counter(); panels=0; arms_total=0
    gate={a:True for a in ('b2','b3','b4','b6','f2','f3','f4','f6','adapt')}
    for i,(rec,case) in enumerate(zip(d['cases'],CASES)):
        check(tuple(rec['case'])==case,'case');check(len(rec['cohorts'])==2,'cohorts')
        n=case[0]; arms=ARMS+(('exactb',) if n==9 else ())
        for h,co in enumerate(rec['cohorts']):
            rows=co['rows'];check(len(rows)==REPS,'reps')
            for r,row in enumerate(rows):
                panels+=1;arms_total+=len(row['arms']);seed=row['seed'];check(seed==1610000+i*10000+h*1000+r,'seed');check(seed not in seeds,'duplicate seed');seeds.add(seed)
                check(set(row['order'])==set(arms) and len(row['order'])==len(arms),'arm order');check(set(row['arms'])==set(arms),'arm set');check(set(row['spatial'])==set(arms)-{'full'},'spatial arms')
                ref=np.array(row['arms']['full']['means']);check(ref.shape==(M,7),'reference shape')
                for a,v in row['arms'].items():
                    y=np.array(v['means']);check(y.shape==(M,7) and np.isfinite(y).all(),'finite means');check(v['s']>0,'runtime');check(np.all(np.isfinite(v['max_abs'])) and min(v['max_abs'])>=0,'max abs');check(v['w']==(n if a in ('full','exactb') else min(n,2*int(a[1:])+1)) if a!='adapt' else v['w'] in {min(n,2*r+1) for r in RADII}|{n},'window size')
                    if a!='full':
                        e=row['spatial'][a];diff=y-ref;close(e['root_max'],abs(diff).max(),'root error');close(e['panel_max'],abs(diff.mean(0)).max(),'panel error');close(e['root_by_obs'],abs(diff).max(0),'obs error');check(e['point_max']>=e['root_max']-1e-11,'pointwise bound')
                        if v['w']==n: check(e['root_max']<1e-10,'full exact')
                for r0 in RADII:
                    e=row['numerical'][str(r0)]; f=np.array(row['arms'][f'f{r0}']['means']);b=np.array(row['arms'][f'b{r0}']['means']);close(e['root_max'],abs(f-b).max(),'local numerical');check(e['point_scaled']<=1e-10,'pointwise numerical gate');max_num=max(max_num,e['point_scaled']);max_root=max(max_root,e['root_max'])
                a=row['arms']['adapt'];used=[];screen=[];prev=None;selected=None;reason=None
                for r0 in RADII:
                    w=min(n,2*r0+1);used.append(w)
                    if w==n: selected='full';reason='exact';break
                    cur=np.array(row['arms'][f'b{r0}']['means'])
                    if prev is not None:
                        gap=float(abs(cur-prev).max());screen.append(gap)
                        if gap<=TOL/2: selected=f'b{r0}';reason='screen';break
                    prev=cur
                if selected is None: selected='full';reason='fallback';used.append(n)
                check(a['used']==used and a['reason']==reason,'adaptive replay');close(a['screens'],screen,'screen replay');close(a['means'],row['arms'][selected]['means'],'adaptive selection result');choices[(i,reason,a['w'])]+=1
            for a in arms:
                v=[r['arms'][a] for r in rows];y=np.array([np.mean(x['means'],axis=0) for x in v]);s=np.array([x['s'] for x in v]);q=co['summary'][a];close(q['median_s'],np.median(s),'median seconds');close(q['speedup'],np.median([r['arms']['full']['s']/r['arms'][a]['s'] for r in rows]),'paired ratio');close(q['max_sd'],y.std(0,ddof=1).max(),'scramble SD');close(q['root_max'],max([r['spatial'][a]['root_max'] for r in rows]) if a!='full' else 0.,'cohort root max');close(q['panel_max'],max([r['spatial'][a]['panel_max'] for r in rows]) if a!='full' else 0.,'cohort panel max')
                if i<4 and a in gate: gate[a]&=q['speedup']>=2 and q['root_max']<=TOL
    fresh=[]
    for i,case in enumerate(CASES):
        n,l,J,t=case;x,p,_=draw(n,1,1660000+i);idx=np.r_[0,nodes(t)[::16],round(t/DT)].astype(np.int64);full,_=window(case,x,p,None,forward,idx)
        for r in (2,3,4,6):
            a,w=window(case,x,p,r,forward,idx);b,_=window(case,x,p,r,backward,idx);e=err(a,b);check(e['point_scaled']<=1e-10,'fresh endpoints');max_num=max(max_num,e['point_scaled']);max_root=max(max_root,e['root_max'])
            za,_=window((n,0.,J,t),x,p,r,backward,idx);check(np.max(abs(za))==0,'harmonic zero');uc=(n,l,0.,t);uf,_=window(uc,x,p,None,forward,idx);ub,_=window(uc,x,p,r,backward,idx);ue=err(uf,ub);check(ue['point_scaled']<=1e-10,'uncoupled window equivalence')
            fresh.append(dict(case=i,r=r,pointwise=e['point_scaled'],uncoupled=ue['point_scaled'],comparisons=int(a.size)))
    check(len(seeds)==48,'panel seed count');check(int((ROOT/'receipts/exit').read_text())==0,'exit');out=dict(checks=count,panels=panels,timed_arms=arms_total,pointwise_comparisons=panels*M*K*7*len(RADII),fresh=fresh,max_numerical_scaled=max_num,max_numerical_root=max_root,gate=gate,adaptive_choices=[dict(case=i,reason=reason,w=w,count=n) for (i,reason,w),n in sorted(choices.items())]);(ROOT/'receipts/verify.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='fresh'},indent=2))
if __name__=='__main__':main()
