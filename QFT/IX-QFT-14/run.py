"""Frozen IX-QFT-14 matching pilot; use pinned IX-QFT-12 kernel."""
import sys, json, time, resource, platform, hashlib, gzip
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'IX-QFT-12'))
from experiment import call,nodes,draw,CASES,DT,OBS
import numpy as np
import networkx as nx
BASE='87dcf0ad9e954eb3f8e4a62b270deeeb77e48831'
ARMS=('joint','mirror','random','learned'); REPS=12; M=512; K=128; FIT=16; AUDIT=8
MIRROR=np.arange(K-1,-1,-1); order=np.random.default_rng(14001).permutation(K); RANDOM=np.empty(K,dtype=int); RANDOM[order[::2]]=order[1::2]; RANDOM[order[1::2]]=order[::2]
PINS={'IX-QFT-12/experiment.py':'8150290b36908cf7915da88e8100742ce348b26d','IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-06/response.py':'97a2db4eb8afc7cf8bea9122ef0765cc386e5d06'}

def check_pins():
    for p,sha in PINS.items():
        b=(ROOT.parent/p).read_bytes(); assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==sha,p

def enumerate_grid(case,n,seed):
    x,p,_=draw(case[0],n,seed); return call(case,x,p,np.broadcast_to(nodes(case[3],K),(n,K)).copy())

def validate(pi):
    assert np.array_equal(np.sort(pi),np.arange(K)); assert np.all(pi!=np.arange(K)); assert np.array_equal(pi[pi],np.arange(K))

def match(v):
    h=v-v.mean(1,keepdims=True); a=h.transpose(1,0,2).reshape(K,-1); g=a@a.T/len(v); d=np.diag(g); C=d[:,None]+d[None,:]+2*g
    G=nx.Graph(); G.add_nodes_from(range(K)); G.add_weighted_edges_from((i,j,float(C[i,j])) for i in range(K) for j in range(i+1,K)); edges=nx.min_weight_matching(G,weight='weight'); pi=np.full(K,-1,dtype=int)
    for i,j in edges:pi[i]=j;pi[j]=i
    validate(pi); return pi,C

def cond(v,pi):
    z=(v+v[:,pi])/2 if pi is not None else v; return z.var(1).mean(0),float(np.abs(z.mean(1)-v.mean(1)).max())

def panel(c,a,seed,pi):
    st=time.perf_counter(); m=M if a=='joint' else M//2; x,p,u=draw(c[0],m,seed); U=np.minimum((K*u).astype(int),K-1); idx=U[:,None] if a=='joint' else np.column_stack((U,pi[U])); v=call(c,x,p,nodes(c[3],K)[idx]); y=v.mean(1); assert np.isfinite(v).all(); return dict(seed=seed,roots=m,evals=int(idx.size),y=y.mean(0).tolist(),max_abs=np.abs(v).max((0,1)).tolist(),s=time.perf_counter()-st)

def summary(rows,fit):
    S={}
    for a in ARMS:
        ps=[r[a] for r in rows]; v=np.array([p['y'] for p in ps]); var=v.var(0,ddof=1); s=sum(p['s'] for p in ps); S[a]=dict(mean=v.mean(0).tolist(),var=var.tolist(),worst_var=float(var.max()),trace_var=float(var.sum()),s=s,charged_s=s+(fit if a=='learned' else 0.0))
    for a,z in S.items():
        for ref in ('joint','mirror'):
            R=S[ref]; z['eff_'+ref]=R['worst_var']*R['s']/(z['worst_var']*z['s']); z['charged_'+ref]=R['worst_var']*R['s']/(z['worst_var']*z['charged_s'])
    return S

def main():
    check_pins(); validate(MIRROR); validate(RANDOM); t0=time.perf_counter(); panel(CASES[0],'joint',14000,None); panel(CASES[0],'mirror',14002,MIRROR); warm=time.perf_counter()-t0; fits=[]; raw={}; cases=[]
    for i,c in enumerate(CASES[:2]):
        start=time.perf_counter(); seed=14100000+i; v=enumerate_grid(c,FIT,seed); mid=time.perf_counter(); pi,C=match(v); end=time.perf_counter(); raw[f'fit{i}']=v; raw[f'cost{i}']=C; costs={a:float(C[np.arange(K),p].sum()/2) for a,p in [('mirror',MIRROR),('random',RANDOM),('learned',pi)]}; fits.append(dict(seed=seed,pi=pi.tolist(),costs=costs,enum_s=mid-start,match_s=end-mid,s=end-start)); print('fit',i,costs,'seconds',end-start,flush=True)
    for i,c in enumerate(CASES):
        f=fits[i%2]; pi=np.array(f['pi']); maps={'joint':None,'mirror':MIRROR,'random':RANDOM,'learned':pi}; start=time.perf_counter(); av=enumerate_grid(c,AUDIT,14200000+i); raw[f'audit{i}']=av; avs={a:cond(av,p) for a,p in maps.items()}; audit={a:dict(var=v.tolist(),gap=g) for a,(v,g) in avs.items()}; audit_s=time.perf_counter()-start; cohorts=[]
        for h in range(2):
            rows=[]
            for r in range(REPS):
                seed=14300000+100000*i+10000*h+r; shift=r%len(ARMS); rows.append({a:panel(c,a,seed,maps[a]) for a in ARMS[shift:]+ARMS[:shift]})
            sm=summary(rows,f['s']); cohorts.append(dict(rows=rows,summary=sm)); print('case',i,'cohort',h,[(a,round(sm[a]['charged_joint'],3),round(sm[a]['charged_mirror'],3)) for a in ARMS],flush=True)
        cases.append(dict(case=c,fit=i%2,audit_seed=14200000+i,audit_s=audit_s,audit=audit,cohorts=cohorts))
        out=dict(base=BASE,config=dict(reps=REPS,paths=M,nodes=K,fit_roots=FIT,audit_roots=AUDIT,dt=DT,arms=ARMS,random=RANDOM.tolist(),mirror=MIRROR.tolist(),observables=list(OBS)),fits=fits,cases=cases,warm_s=warm,elapsed_s=time.perf_counter()-t0,rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,platform=platform.platform(),numpy=np.__version__,networkx=nx.__version__)
        with gzip.GzipFile(filename=str(ROOT/'receipts/run.json.gz'),mode='wb',mtime=0) as q:q.write((json.dumps(out,separators=(',',':'),allow_nan=False)+'\n').encode())
        np.savez_compressed(ROOT/'receipts/enumerations.npz',**raw)
if __name__=='__main__':main()
