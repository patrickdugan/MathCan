"""Replay archived matching, seed separation, conditional means and timing metrics."""
from pathlib import Path
import json,gzip,hashlib,itertools
import numpy as np
import networkx as nx
from run import ROOT,BASE,ARMS,CASES,DT,K,FIT,AUDIT,M,REPS,PINS,enumerate_grid
R=ROOT/'receipts'
checks=0
def ck(x,why):
    global checks
    assert bool(x),why
    checks+=1

def close(a,b,why,atol=1e-10):
    ck(np.allclose(a,b,rtol=1e-11,atol=atol),why)

def validate(p):
    ck(p.shape==(K,), 'shape'); ck(np.array_equal(np.sort(p),np.arange(K)), 'permutation');ck(np.all(p!=np.arange(K)), 'no fixed point');ck(np.array_equal(p[p],np.arange(K)), 'involution')

def allmatch(ids):
    if not ids:yield [];return
    a=ids[0]
    for b in ids[1:]:
        for tail in allmatch([x for x in ids[1:] if x!=b]):yield [(a,b)]+tail

def main():
    for line in (ROOT/'frozen.sha256').read_text().splitlines():
        digest,path=line.split();ck(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'frozen '+path)
    for path,digest in PINS.items():
        b=(ROOT.parent/path).read_bytes();ck(hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==digest,'pin '+path)
    d=json.loads(gzip.decompress((R/'run.json.gz').read_bytes())); arrays=np.load(R/'enumerations.npz',allow_pickle=False); cfg=d['config']; ck(d['base']==BASE,'base');ck(len(d['cases'])==4,'cases');ck(len(d['fits'])==2,'fits');ck((cfg['reps'],cfg['paths'],cfg['nodes'],cfg['fit_roots'],cfg['audit_roots'],cfg['dt'])==(REPS,M,K,FIT,AUDIT,DT),'config');ck(cfg['arms']==list(ARMS),'arms'); mirror=np.array(cfg['mirror']);rand=np.array(cfg['random']);validate(mirror);validate(rand); seeds=set(); maxgap=0.; minprimary=1e99;mintransfer=1e99
    # Direct squared pair sums, independent of Gram-matrix cost construction.
    for i,f in enumerate(d['fits']):
        v=arrays[f'fit{i}'];ck(v.shape==(FIT,K,7),'fit dimensions');ck(np.isfinite(v).all(),'finite fit'); ck(f['seed']==14100000+i,'fit seed');ck(f['seed'] not in seeds,'new fit seed');seeds.add(f['seed']); p=np.array(f['pi']);validate(p); h=v-v.mean(1,keepdims=True); C=np.mean(np.sum((h[:,:,None,:]+h[:,None,:,:])**2,axis=-1),axis=0);close(C,arrays[f'cost{i}'],'cost replay');
        for a,pi in [('mirror',mirror),('random',rand),('learned',p)]:close(C[np.arange(K),pi].sum()/2,f['costs'][a],a+' cost')
        ck(f['costs']['learned']<=min(f['costs']['mirror'],f['costs']['random'])+1e-8,'learned vs controls'); close(f['s'],f['enum_s']+f['match_s'],'fit time');ck(f['s']>0,'fit cost')
        # Replay floating-point solver (not a formal global-optimality certificate).
        G=nx.Graph(); G.add_nodes_from(range(K));G.add_weighted_edges_from((a,b,float(C[a,b])) for a in range(K) for b in range(a+1,K)); E=nx.min_weight_matching(G);close(sum(C[a,b] for a,b in E),f['costs']['learned'],'solver objective')
        # Independently enumerate small complete subgraphs to check solver behavior.
        for z in range(0,32,8):
            ids=list(range(z,z+8)); G=nx.Graph();G.add_nodes_from(ids);G.add_weighted_edges_from((a,b,float(C[a,b])) for a,b in itertools.combinations(ids,2));E=nx.min_weight_matching(G);close(sum(C[a,b] for a,b in E),min(sum(C[a,b] for a,b in m) for m in allmatch(ids)),'8-node exhaustive matching')
    for i,c in enumerate(d['cases']):
        ck(tuple(c['case'])==CASES[i],'case');ck(c['fit']==i%2,'frozen transfer');f=d['fits'][c['fit']];p=np.array(f['pi']);v=arrays[f'audit{i}'];ck(v.shape==(AUDIT,K,7),'audit dimensions');ck(np.isfinite(v).all(),'finite audit');ck(c['audit_seed']==14200000+i,'audit seed');ck(c['audit_seed'] not in seeds,'new audit seed');seeds.add(c['audit_seed']);ck(c['audit_s']>0,'audit time');
        for a,pi in [('joint',None),('mirror',mirror),('random',rand),('learned',p)]:
            z=v if pi is None else (v+v[:,pi])/2; close(z.mean(1),v.mean(1),'conditional identity'); gap=float(np.abs(z.mean(1)-v.mean(1)).max());maxgap=max(maxgap,gap);close(gap,c['audit'][a]['gap'],'audit gap');close(z.var(1).mean(0),c['audit'][a]['var'],'conditional variance')
        ck(len(c['cohorts'])==2,'cohorts')
        for h,co in enumerate(c['cohorts']):
            rows=co['rows'];S=co['summary'];ck(len(rows)==REPS,'rows');
            for r,row in enumerate(rows):
                seed=14300000+100000*i+10000*h+r;ck(seed not in seeds,'new test seed');seeds.add(seed);ck(set(row)==set(ARMS),'row arms');
                for a in ARMS:
                    z=row[a];ck(z['seed']==seed,'paired seed');ck(z['roots']==(M if a=='joint' else M//2),'root count');ck(z['evals']==M,'eval count');ck(np.isfinite(z['y']).all() and len(z['y'])==7,'finite panel');ck(z['s']>0,'runtime');ck(np.isfinite(z['max_abs']).all() and np.all(np.array(z['max_abs'])>=np.abs(z['y'])),'extreme retained')
            for a in ARMS:
                v=np.array([r[a]['y'] for r in rows]);var=v.var(0,ddof=1);s=sum(r[a]['s'] for r in rows);charged=s+(f['s'] if a=='learned' else 0);z=S[a];close(v.mean(0),z['mean'],'mean');close(var,z['var'],'variance');close(var.max(),z['worst_var'],'worst var');close(var.sum(),z['trace_var'],'trace var');close(s,z['s'],'runtime replay');close(charged,z['charged_s'],'charged time');
                for b in ('joint','mirror'):
                    num=S[b]['worst_var']*S[b]['s'];close(num/(var.max()*s),z['eff_'+b],'inference eff');close(num/(var.max()*charged),z['charged_'+b],'charged eff')
            gain=min(S['learned']['charged_joint'],S['learned']['charged_mirror']);
            if i<2:minprimary=min(minprimary,gain)
            else:mintransfer=min(mintransfer,gain)
    ck(len(seeds)==102,'seed counts');ck((R/'exit').read_text().strip()=='0','exit');ck(d['elapsed_s']>0 and d['rss_kib']>0,'resource record');
    # Fresh harmonic-zero and independent conditional identity check.
    v=enumerate_grid((9,0.,.4,4.),2,14999991);ck(np.array_equal(v,np.zeros_like(v)),'harmonic zero');v=enumerate_grid(CASES[0],2,14999992);p=np.array(d['fits'][0]['pi']);close(((v+v[:,p])/2).mean(1),v.mean(1),'fresh identity')
    result=dict(checks=checks,pass_all=True,max_conditional_mean_gap=maxgap,unique_archived_base_seeds=len(seeds),worst_primary_charged=minprimary,worst_transfer_charged=mintransfer,advanced=bool(minprimary>=2 and mintransfer>=1))
    (R/'verify.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':main()
