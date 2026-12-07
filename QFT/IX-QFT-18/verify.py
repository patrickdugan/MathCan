"""Independent numerical receipt replay and fresh kernel controls."""
from pathlib import Path
import json,gzip,hashlib,math,csv,sys
import numpy as np
import run as E
ROOT=Path(__file__).parent; R=ROOT/'receipts'; checks=0

def ck(x,label=''):
    global checks
    assert bool(x),label
    checks+=1

def same(a,b,label=''):
    ck(np.allclose(a,b,rtol=2e-12,atol=2e-13),label)

def file_hash(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def audit():
    E.check_pins(); ck(True,'pins')
    for ln in (ROOT/'frozen.sha256').read_text().splitlines():
        h,p=ln.split();ck(file_hash(ROOT/p)==h,p)
    ck((R/'exit').read_text().strip()=='0','successful exit')
    with gzip.open(R/'run.json.gz','rt') as f:d=json.load(f)
    ck(d['base']==E.BASE);ck(d['pins']==E.PINS);ck(d['obs']==E.f17.OBS);ck(len(d['cases'])==5)
    ck(d['config']==dict(dt=E.DT,k=E.K,reps=E.REPS,ref_reps=E.REF_REPS,ref_m=E.REF_M,budget=E.BUDGET,arms=list(E.ARMS),cal_m=E.CAL_M))
    seen=set(); records=[]; all_pri={a:[] for a in E.CANDIDATES};all_scale={a:[] for a in E.CANDIDATES}; all_bias={a:[] for a in E.CANDIDATES};all_root={a:[] for a in E.CANDIDATES}; panel_count=0;test_roots=0;test_nodes=0
    def seed(s):
        ck(s not in seen,'seed collision');seen.add(s)
    for i,c in enumerate(d['cases']):
        ck(tuple(c['case'])==E.CASES[i]);cal=c['calibration']; refs=c['reference']['rows']; ref=c['reference']['summary']; ck(len(refs)==E.REF_REPS);ck(len(c['cohorts'])==2)
        for a in E.ARMS:
            rows=cal['rows'][a];ck(len(rows)==3)
            for j,r in enumerate(rows):
                seed(r['seed']);ck(r['seed']==1800000+i*10000+j*100+E.ARMS.index(a));ck(r['m']==E.CAL_M[a]);ck(r['s']>0);ck(r['nodes']==(1 if a=='joint' else 2 if a=='mirror' else 128))
            per=np.median([r['s']/r['m'] for r in rows]);m=2**int(np.clip(round(math.log2(E.BUDGET/per)),3,11));ck(cal['counts'][a]==m)
        full=[]; delta={a:[] for a in E.CANDIDATES};roots={a:[] for a in E.CANDIDATES}
        for j,r in enumerate(refs):
            seed(r['seed']);ck(r['seed']==18100000+i*10000+j);ck(r['m']==E.REF_M);ck(r['ref_s']>0 and r['bias_audit_s']>0)
            f=np.array(r['full']);ck(f.shape==(E.REF_M,7) and np.isfinite(f).all());full.append(f)
            for a in E.CANDIDATES:
                g=np.array(r['diff'][a]);ck(g.shape==f.shape and np.isfinite(g).all());delta[a].append(g.mean(0));roots[a].append(abs(g).max())
        f=np.array(full);means=f.mean(1);mu=means.mean(0);se=means.std(0,ddof=1)/np.sqrt(E.REF_REPS);same(mu,ref['mean']);same(se,ref['se']);same(f.reshape(-1,7).var(0,ddof=1),ref['root_var'])
        bdata={}
        for a in E.CANDIDATES:
            q=np.array(delta[a]);b=q.mean(0);bse=q.std(0,ddof=1)/np.sqrt(len(q));bs=abs(b)+3*bse;rb=ref['bias'][a]
            for field,val in [('mean',b),('se',bse),('screen',bs),('max_screen',max(bs)),('root_max',max(roots[a]))]:same(rb[field],val,field)
            bdata[a]=(b,bs);all_bias[a].append(max(bs));all_root[a].append(max(roots[a]))
        for h,cohort in enumerate(c['cohorts']):
            rows=cohort['rows'];ck(len(rows)==E.REPS)
            for j,r in enumerate(rows):
                seed(r['seed']);ck(r['seed']==18200000+i*10000+h*1000+j);ck(r['order']==list(E.ARMS[(j+h)%4:]+E.ARMS[:(j+h)%4]));ck(set(r['arms'])==set(E.ARMS))
                for a,p in r['arms'].items():
                    ck(p['seed']==r['seed']);ck(p['m']==cal['counts'][a]);ck(p['nodes']==(1 if a=='joint' else 2 if a=='mirror' else 128));ck(p['s']>0);ck(len(p['y'])==7 and np.isfinite(p['y']).all());ck(len(p['max_abs_root'])==7 and np.all(np.array(p['max_abs_root'])>=abs(np.array(p['y']))-1e-12));panel_count+=1;test_roots+=p['m'];test_nodes+=p['m']*p['nodes']
            metrics={}
            for a in E.ARMS:
                p=[r['arms'][a] for r in rows];y=np.array([v['y'] for v in p]);v=y.var(0,ddof=1);b,bs=bdata.get(a,(np.zeros(7),np.zeros(7)));loss=((y-mu)**2).mean(0);ss=sum(r['s'] for r in p);cs=sum(r['s'] for r in cal['rows'][a]);mse=v+b*b;sc=v+bs*bs
                sm=cohort['summary'][a];metric=dict(mean=y.mean(0),variance=v,mse_proxy=mse,mse_screen=sc,ref_mse=loss,max_mse=max(mse),max_mse_screen=max(sc),max_ref_mse=max(loss),sum_s=ss,cal_s=cs,median_s=np.median([r['s'] for r in p]));metrics[a]=metric
                for k,val in metric.items():same(sm[k],val,k)
            for a in E.CANDIDATES:
                cc=metrics[a]
                for b in E.BASELINES:
                    bb=metrics[b]; cost=(bb['sum_s']+bb['cal_s'])/(cc['sum_s']+cc['cal_s']);rat=dict(cost_ratio=cost,proxy_eff=bb['max_mse']/cc['max_mse']*cost,screen_eff=bb['max_mse_screen']/cc['max_mse_screen']*cost,ref_eff=bb['max_ref_mse']/cc['max_ref_mse']*cost,unadjusted_ref_ratio=bb['max_ref_mse']/cc['max_ref_mse'],inference_proxy_eff=bb['max_mse']/cc['max_mse']*bb['sum_s']/cc['sum_s'])
                    for k,val in rat.items():same(cohort['summary'][a]['versus'][b][k],val,k)
                    (all_pri if i<4 else all_scale)[a].append(rat)
                    records.append(dict(case=i,n=c['case'][0],lambda_=c['case'][1],t=c['case'][3],cohort=h,candidate=a,baseline=b,roots_candidate=cal['counts'][a],roots_baseline=cal['counts'][b],candidate_ms=1000*cc['median_s'],baseline_ms=1000*bb['median_s'],candidate_ref_se=max(se),bias_screen=max(bdata[a][1]),root_max=max(roots[a]),**rat))
    for a in E.CANDIDATES:
        p=all_pri[a];s=all_scale[a];g=d['gate'][a];pmin=min(min(r[k] for k in ('proxy_eff','screen_eff','ref_eff')) for r in p);smin=min(min(r[k] for k in ('proxy_eff','screen_eff','ref_eff')) for r in s);match=all(2/3<=r['cost_ratio']<=1.5 for r in p+s);bs=max(all_bias[a]);rm=max(all_root[a]);adv=pmin>=2 and smin>=1 and match and bs<=.005 and rm<=.005
        for k,val in dict(min_primary=pmin,min_scaling=smin,max_bias_screen=bs,max_root_error=rm).items():same(g[k],val,k)
        ck(g['matched']==match);ck(g['advance']==adv)
    ck(panel_count==480);ck(len(records)==40);ck(len(seen)==220)
    # Fresh independent roots: exact finite-node mean identity and sparse/mirror controls.
    max_node=0.;max_identity=0.;harm=0.;forced_equiv=0.
    for i,case in enumerate(E.CASES):
        n,l,J,t=case; ns=E.f17.nodes(t);x,p,u=E.draw(n,2,18900000+i);j=n//2;sites=np.arange(j-2,j+3,dtype=np.int64)
        full=E.f17.forward(x,p,t,E.DT,l,J,j,sites,ns);ix=np.minimum((128*u).astype(int),127)
        a=E.eval_arm(case,'joint',x,p,u);m=E.eval_arm(case,'mirror',x,p,u);truth=full[np.arange(2),ix]
        e=max(abs(a[:,0]-truth).max(),abs(m[:,0]-truth).max(),abs(m[:,1]-full[np.arange(2),127-ix]).max());ck(e<1e-10);max_node=max(max_node,e)
        e=abs((.5*(full+full[:,::-1])).mean(1)-full.mean(1)).max();ck(e<1e-10);max_identity=max(max_identity,e)
        prep=E.f17.prepare(x,p,t,E.DT,l,J)
        # same forced window via independently propagated sparse forward jets
        for r in (3,4):
            q=ns[::31];back=E.f17.forced(case,prep,r,q,True)[0];fw=E.f17.forced(case,prep,r,q,False)[0];err=abs(back-fw).max();ck(err<1e-9);forced_equiv=max(forced_equiv,err)
        for a in E.ARMS:
            q=E.eval_arm((n,0.,J,t),a,x,p,u);e=abs(q).max();ck(e==0.);harm=max(harm,e)
    with (R/'summary.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
    result=dict(checks=checks,test_panels=panel_count,test_roots=test_roots,test_insertions=test_nodes,reference_roots=5*E.REF_REPS*E.REF_M,reference_insertions=5*E.REF_REPS*E.REF_M*128,unique_base_seeds=len(seen),max_sparse_node_error=max_node,max_mirror_conditional_mean_error=max_identity,max_forced_kernel_error=forced_equiv,max_harmonic_response=harm,gate=d['gate'])
    (R/'verify.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':audit()
