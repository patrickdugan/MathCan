"""Independently replay post-pilot block-count calibration and fresh campaigns."""
from pathlib import Path
import gzip,json,hashlib,csv
import numpy as np
ROOT=Path(__file__).resolve().parent;R=ROOT/'receipts'
checks=0
ARMS=('joint','mirror','force7','force9'); CAND=ARMS[2:];BASE=ARMS[:2]
def ck(p,label=''):
    global checks
    assert bool(p),label;checks+=1
def same(x,y,label=''):ck(np.allclose(x,y,rtol=2e-12,atol=2e-13),label)
def main():
    for ln in (ROOT/'confirm.sha256').read_text().splitlines():
        h,p=ln.split();ck(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h,p)
    ck((R/'confirm.exit').read_text().strip()=='0');d=json.load(gzip.open(R/'confirm.json.gz'));orig=json.load(gzip.open(R/'run.json.gz'))
    ck(d['main_receipt_sha256']==hashlib.sha256((R/'run.json.gz').read_bytes()).hexdigest());ck(d['base']==orig['base']);ck(d['selection']==[0,1] and d['reps']==12 and d['target']==.1);ck(len(d['cases'])==2)
    seen=set();cal_seeds=set();test_seeds=set();total_blocks=0;total_roots=0;total_insertions=0;records=[];total_panels=0
    # main seed separation
    for c in orig['cases']:
        seen.update(r['seed'] for a in ARMS for r in c['calibration']['rows'][a]);seen.update(r['seed'] for r in c['reference']['rows']);seen.update(r['seed'] for h in c['cohorts'] for r in h['rows'])
    for i,c in enumerate(d['cases']):
        ck(c['case_index']==i and c['case']==orig['cases'][i]['case']);cal=c['calibration'];o=orig['cases'][i]['calibration'];ref=orig['cases'][i]['reference']['summary'];mu=np.array(ref['mean']);ck(len(c['cohorts'])==2)
        for a in ARMS:
            m=max(2,o['counts'][a]//4);ck(cal['block_m'][a]==m);prior=sum(x['s'] for x in o['rows'][a]);same(prior,cal['previous_cal_s'][a]);r=cal['rows'][a];ck(len(r)==4);same(r[-1]['s'],prior);ck(r[-1]['seed'] is None and r[-1]['m']==0)
            for j,z in enumerate(r[:3]):
                seed=18400000+i*10000+ARMS.index(a)*100+j*20;ck(z['seed']==seed and seed not in seen and seed not in cal_seeds);cal_seeds.add(seed);ck(z['m']==m and z['s']>0)
            own=sum(x['s'] for x in r[:3]);L=int(np.clip(round((.1-(prior+own)/12)/np.median([z['s'] for z in r[:3]])),1,24));ck(cal['blocks'][a]==L and cal['counts'][a]==m*L)
        for h,ch in enumerate(c['cohorts']):
            rows=ch['rows'];ck(len(rows)==12)
            for j,r in enumerate(rows):
                seed=18500000+i*100000+h*10000+j*100;ck(r['seed']==seed and r['order']==list(ARMS[(h+j)%4:]+ARMS[:(h+j)%4]));ck(set(r['arms'])==set(ARMS));local=set()
                for a,p in r['arms'].items():
                    m=cal['block_m'][a];L=cal['blocks'][a];nodes=1 if a=='joint' else 2 if a=='mirror' else 128;parts=p['blocks'];ck(p['m']==m*L and p['nodes']==nodes and len(parts)==L and p['seed']==seed);ck(p['s']>=sum(v['s'] for v in parts));total_panels+=1
                    for b,q in enumerate(parts):
                        s=seed+b;ck(q['seed']==s and s not in seen and s not in cal_seeds and s not in test_seeds);local.add(s);ck(q['m']==m and q['nodes']==nodes and q['s']>0);ck(len(q['y'])==7 and np.isfinite(q['y']).all());total_blocks+=1;total_roots+=m;total_insertions+=m*nodes
                    same(p['y'],np.mean([q['y'] for q in parts],0));same(p['max_abs_root'],np.max([q['max_abs_root'] for q in parts],0))
                test_seeds.update(local)
            metrics={}
            for a in ARMS:
                p=[r['arms'][a] for r in rows];y=np.array([v['y'] for v in p]);v=y.var(0,ddof=1);b=np.array(ref['bias'][a]['mean']) if a in CAND else np.zeros(7);bs=np.array(ref['bias'][a]['screen']) if a in CAND else np.zeros(7);loss=((y-mu)**2).mean(0);ss=sum(r['s'] for r in p);cs=sum(r['s'] for r in cal['rows'][a]);mse=v+b*b;sc=v+bs*bs;metric=dict(mean=y.mean(0),variance=v,mse_proxy=mse,mse_screen=sc,ref_mse=loss,max_mse=max(mse),max_mse_screen=max(sc),max_ref_mse=max(loss),sum_s=ss,cal_s=cs,median_s=np.median([r['s'] for r in p]));metrics[a]=metric
                for k,val in metric.items():same(ch['summary'][a][k],val,k)
            for a in CAND:
                cc=metrics[a]
                for b in BASE:
                    bb=metrics[b];cost=(bb['sum_s']+bb['cal_s'])/(cc['sum_s']+cc['cal_s']);rat=dict(cost_ratio=cost,proxy_eff=bb['max_mse']/cc['max_mse']*cost,screen_eff=bb['max_mse_screen']/cc['max_mse_screen']*cost,ref_eff=bb['max_ref_mse']/cc['max_ref_mse']*cost,unadjusted_ref_ratio=bb['max_ref_mse']/cc['max_ref_mse'],inference_proxy_eff=bb['max_mse']/cc['max_mse']*bb['sum_s']/cc['sum_s'])
                    for k,val in rat.items():same(ch['summary'][a]['versus'][b][k],val,k)
                    records.append(dict(case=i,cohort=h,candidate=a,baseline=b,roots_candidate=cal['counts'][a],roots_baseline=cal['counts'][b],candidate_ms=1000*cc['median_s'],baseline_ms=1000*bb['median_s'],**rat))
    ck(total_panels==192 and len(records)==16);ck(len(cal_seeds)==24);summary={}
    for a in CAND:
        rows=[r for r in records if r['candidate']==a];summary[a]=dict(min_eff=min(min(r[k] for k in ('proxy_eff','screen_eff','ref_eff')) for r in rows),min_cost_ratio=min(r['cost_ratio'] for r in rows),max_cost_ratio=max(r['cost_ratio'] for r in rows),matched=all(2/3<=r['cost_ratio']<=1.5 for r in rows));summary[a]['advance']=bool(summary[a]['matched'] and summary[a]['min_eff']>=2)
    with (R/'confirm_summary.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
    result=dict(checks=checks,panels=total_panels,blocks=total_blocks,roots=total_roots,insertions=total_insertions,unique_test_block_seeds=len(test_seeds),unique_calibration_seeds=len(cal_seeds),gate=summary);(R/'verify_confirm.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
