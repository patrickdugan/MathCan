"""LTS-GYM-04: cost-calibrated selection among exact recurrence search policies.
Python 3.10+, SymPy. No LLM, Lean or neural-model calls.
"""
import argparse
import hashlib
import json
import random
import statistics
import time
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from transfer import CAP, STAGES, term, digest, canonical, generating_certificate, verify, bm_steps, mul
from navigate import factor_bank, residual, bm_last

PRIME=65537
FAMILIES=('long_phase_affine','signed_repeated_root','sparse_long_phase','shared_polynomial_offset')
MODES=('every','overdetermined','gated_full','modular_top1','modular_top2','modular_atoms_only','modular_direct')
# Extra external costs in milliseconds of equivalent CPU expense.
OBS_COSTS=(0,0.1,1,10,100)
VERIFY_COSTS=(0,0.1,1,10,100)


def make_fresh(previous):
    seen={tuple(r['prefix']) for r in previous}
    out=[]; duplicates=0
    for family in FAMILIES:
        rng=random.Random('LTS-GYM-04-20261130/'+family)
        while sum(r['family']==family for r in out)<30:
            p=rng.choice([5,6]) if family in ('long_phase_affine','sparse_long_phase') else rng.choice([2,3,4])
            r,t=rng.sample([2,3,5,7,11],2)
            c=lambda:rng.choice(tuple(range(-9,0))+tuple(range(1,10)))
            if family=='long_phase_affine':
                rows=[[(c(),0,r),(c(),0,1)] for _ in range(p)]
            elif family=='signed_repeated_root':
                rows=[[(c(),2,-r),(c(),0,-r),(c(),0,1)] for _ in range(p)]
            elif family=='sparse_long_phase':
                rows=[[(c(),0,r)] if j%3==0 else ([(c(),0,-t)] if j%3==1 else []) for j in range(p)]
            else:
                b=c(); rows=[[(b*p,1,1),(b*j+c(),0,1),(c(),0,r)] for j in range(p)]
            seq=tuple(term(rows,n) for n in range(CAP))
            if seq in seen:
                duplicates+=1;continue
            seen.add(seq)
            cert=generating_certificate(rows)
            L,k=list(bm_steps(seq))[-1]
            assert verify(cert,L,k) and L>0
            bad=list(k);bad[-1]+=1
            assert not verify(cert,L,bad)
            out.append({'id':digest(rows),'family':family,'rows':rows,'prefix':list(seq),'order':L,'coefficients':[str(x) for x in k]})
    return out,duplicates


def mod_coeff(c):
    # A missing inverse disables the filter rather than discarding a valid candidate.
    if any(x.denominator%PRIME==0 for x in c):return None
    return tuple(x.numerator*pow(x.denominator,-1,PRIME)%PRIME for x in c)


def mod_residual(seq,c):
    return [sum(a*seq[i-j] for j,a in enumerate(c) if a)%PRIME for i in range(len(c)-1,len(seq))]


def mod_order(seq):
    c,b=[1],[1];L,m,delta=0,1,1
    for n,x in enumerate(seq):
        c += [0]*max(0,L+1-len(c))
        d=(x+sum(c[i]*seq[n-i] for i in range(1,L+1)))%PRIME
        if not d:m+=1;continue
        old=c[:];c += [0]*max(0,len(b)+m-len(c))
        q=d*pow(delta,-1,PRIME)%PRIME
        for i,v in enumerate(b):c[i+m]=(c[i+m]-q*v)%PRIME
        if 2*L<=n:L,b,delta,m=n+1-L,old,d,1
        else:m+=1
    return L


def prepare_bank(train):
    whole,atoms=factor_bank(train)
    return [(c,s,mod_coeff(c)) for c,s in whole.items()],[(c,s,mod_coeff(c)) for c,s in atoms.most_common(8)]


def retrieve(seq,whole,atoms,mode,stats):
    n=len(seq); modular=mode.startswith('modular'); reduced=[x%PRIME for x in seq]
    if mode!='modular_atoms_only':
        proposals=[]
        for c,s,mc in whole:
            d=len(c)-1
            if n-d<2:continue
            stats['whole_trials']+=1
            if modular and mc is not None:
                # Modular mismatch is a sound exclusion for the prefix equation.
                if any(sum(a*reduced[i-j] for j,a in enumerate(mc) if a)%PRIME for i in range(d,n)):continue
            stats['whole_exact']+=1
            if not any(residual(seq,c)):proposals.append((n-d,s,-d,c))
        if proposals:return max(proposals,key=lambda x:x[:3])[3],'whole'
    ranked=[]
    for a,s,ma in atoms:
        d=len(a)-1
        if n-d<3:continue
        stats['atom_trials']+=1
        if modular and ma is not None:
            slack=n-d-2*mod_order(mod_residual(reduced,ma))
            if slack<1:continue
        else:slack=n-d
        ranked.append((slack,s,-d,a))
    if modular:
        ranked.sort(key=lambda x:x[:3],reverse=True)
        ranked=ranked[:2 if mode=='modular_top2' else 1]
    proposals=[]
    for _,s,_,a in ranked:
        d=len(a)-1;stats['atom_exact']+=1
        l,b=bm_last(residual(seq,a))
        slack=n-d-2*l
        if slack<1:continue
        k=tuple(mul(a,b));order=len(k)-1
        if order!=d+l or any(residual(seq,k)):continue
        proposals.append((slack,s,-order,k))
    if proposals:return max(proposals,key=lambda x:x[:3])[3],'composed'
    return None,'none'


def solve(row,cert,bank,mode):
    start=time.process_time_ns(); stats=Counter();calls=0;verified=False
    seq=row['prefix']; whole,atoms=bank
    stages=iter(bm_steps(seq)) if mode!='modular_direct' else None
    source='none'
    for n in STAGES:
        visible=seq[:n]
        if stages is None:
            if n!=CAP and n<=2*mod_order([x%PRIME for x in visible]):continue
            L,c=bm_last(visible)
        else:L,c=next(stages)
        if mode=='every' or n>2*L or n==CAP:proposal,source=c,'direct'
        elif mode in ('overdetermined','modular_direct'):continue
        else:proposal,source=retrieve(visible,whole,atoms,mode,stats)
        if proposal is None:continue
        calls+=1
        # Do the exact certificate work even when degree is wrong. Minimality label is evaluator-only.
        valid=verify(cert,len(proposal)-1,proposal)
        verified=valid and len(proposal)-1==row['order']
        if verified:break
    return {'id':row['id'],'family':row['family'],'ok':verified,'terms':n,'calls':calls,'cpu_ms':(time.process_time_ns()-start)/1e6,'source':source,**{k:stats[k] for k in ('whole_trials','whole_exact','atom_trials','atom_exact')}}


def evaluate(rows,bank,repeats):
    certs=[generating_certificate(r['rows']) for r in rows]
    output={m:[] for m in MODES}
    for repeat in range(repeats):
        modes=list(MODES);random.Random(104+repeat).shuffle(modes)
        for m in modes:
            output[m].append([solve(r,c,bank,m) for r,c in zip(rows,certs)])
    result={}
    for m,runs in output.items():
        first=runs[0]
        for run in runs[1:]:
            assert [{k:v for k,v in r.items() if k!='cpu_ms'} for r in run]==[{k:v for k,v in r.items() if k!='cpu_ms'} for r in first]
        for i,r in enumerate(first):r['cpu_ms']=statistics.median(run[i]['cpu_ms'] for run in runs)
        result[m]=first
    return result


def summarize(result):
    return {m:{'n':len(rs),'success':sum(r['ok'] for r in rs),'mean_terms':statistics.mean(r['terms'] for r in rs),'mean_calls':statistics.mean(r['calls'] for r in rs),'mean_cpu_ms':statistics.mean(r['cpu_ms'] for r in rs),'sources':dict(Counter(r['source'] for r in rs)),'whole_exact':sum(r['whole_exact'] for r in rs),'atom_exact':sum(r['atom_exact'] for r in rs)} for m,rs in result.items()}


def cost(s,co,cv):return s['mean_cpu_ms']+co*s['mean_terms']+cv*s['mean_calls']


def select(dev,co,cv):
    valid=[m for m in MODES if dev[m]['success']==dev[m]['n']]
    if not valid:raise RuntimeError('no complete calibration policy')
    return min(valid,key=lambda m:cost(dev[m],co,cv))


def main():
    p=argparse.ArgumentParser();p.add_argument('original',type=Path);p.add_argument('confirm',type=Path);p.add_argument('--out',type=Path,required=True);p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    original=[json.loads(x) for x in a.original.read_text().splitlines()];confirm=[json.loads(x) for x in a.confirm.read_text().splitlines()]
    train=[r for r in original if r['split']=='train'];dev=[r for r in original if r['split']=='dev']+[r for r in confirm if r['split']=='test']
    fresh,duplicates=make_fresh(original+confirm);assert len(fresh)==120
    bank=prepare_bank(train)
    a.out.mkdir(parents=True,exist_ok=True)
    data=''.join(canonical(r)+'\n' for r in fresh); (a.out/'private_fresh.jsonl').write_text(data)
    dev_results=evaluate(dev,bank,a.repeats);ds=summarize(dev_results)
    # Freeze all 25 choices using only calibration outcomes before scoring fresh tasks.
    choices=[{'observation_ms':co,'verifier_ms':cv,'policy':select(ds,co,cv)} for co in OBS_COSTS for cv in VERIFY_COSTS]
    (a.out/'policy_frozen.json').write_text(json.dumps(choices,indent=2)+'\n')
    test_results=evaluate(fresh,bank,a.repeats);ts=summarize(test_results)
    for row in choices:
        co,cv,m=row['observation_ms'],row['verifier_ms'],row['policy']
        best=min((k for k in MODES if ts[k]['success']==ts[k]['n']),key=lambda k:cost(ts[k],co,cv))
        row.update({'test_cost_ms':cost(ts[m],co,cv),'test_success':ts[m]['success'],'hindsight_best':best,'hindsight_cost_ms':cost(ts[best],co,cv),'regret_ms':cost(ts[m],co,cv)-cost(ts[best],co,cv),'overdetermined_cost_ms':cost(ts['overdetermined'],co,cv)})
    result={'id':'LTS-GYM-04','train':len(train),'calibration':len(dev),'fresh':len(fresh),'families':FAMILIES,'duplicate_prefixes_skipped':duplicates,'fresh_sha256':hashlib.sha256(data.encode()).hexdigest(),'repeats':a.repeats,'whole_bank':len(bank[0]),'atom_bank':len(bank[1]),'calibration_results':ds,'fresh_results':ts,'price_grid':choices,'scope':'CPU search and exact certificate per proposal, excludes shared setup and simulated external observation/verification charges; minimality degree is evaluator-only; public deterministic synthetic replay','lean_compiled':False,'llm_rollouts':0}
    (a.out/'cost_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    (a.out/'task_results.json').write_text(json.dumps({'calibration':dev_results,'fresh':test_results},indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
