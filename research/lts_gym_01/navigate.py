"""LTS-GYM-03: training-only recurrence lemma library; exact live verifier calls.
This is a symbolic retrieval proxy, not Pocket Goblin or Lean.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
import time
from sympy import Poly, QQ, symbols, factor_list
from transfer import STAGES, generating_certificate, verify, bm_steps, mul


def factor_bank(rows):
    z=symbols('z'); whole=Counter(); atoms=Counter()
    for row in rows:
        if row['split']!='train':continue
        c=tuple(F(x) for x in row['coefficients']);whole[c]+=1
        _,factors=factor_list(Poly.from_list(list(reversed(c)),z,domain=QQ))
        for poly,e in factors:
            p=tuple(F(v/poly.eval(0)) for v in reversed(poly.all_coeffs()))
            atoms[p]+=e
    return whole,atoms


def residual(seq,c):
    return [sum(c[j]*seq[i-j] for j in range(len(c))) for i in range(len(c)-1,len(seq))]


def bm_last(seq):
    # General-length exact BM; same recurrence update as transfer.bm_steps.
    c,b=[F(1)],[F(1)];L,m,delta=0,1,F(1)
    for n,x in enumerate(seq):
        c += [F(0)]*max(0,L+1-len(c))
        d=F(x)+sum(c[i]*seq[n-i] for i in range(1,L+1))
        if d==0:m+=1;continue
        old=c[:];c += [F(0)]*max(0,len(b)+m-len(c))
        for i,v in enumerate(b):c[i+m]-=d/delta*v
        if 2*L<=n:L,b,delta,m=n+1-L,old,d,1
        else:m+=1
    return L,tuple((c+[F(0)]*(L+1))[:L+1])


def propose(seq,whole,atoms,mode):
    n=len(seq);L,c=bm_last(seq)
    proposals=[];trials=0
    if mode=='gated' and (n>2*L or n==STAGES[-1]):
        return c,'bm',trials
    # All candidates satisfy observable consistency before verification.
    if mode in ('whole','composed','gated'):
        for k,support in whole.items():
            order=len(k)-1
            if n-order<2:continue
            trials+=1
            if not any(residual(seq,k)):
                proposals.append((n-order,support,-order,k,'whole'))
        if proposals:
            p=max(proposals,key=lambda x:x[:3]);return p[3],p[4],trials
    if mode in ('composed','gated'):
        for a,support in atoms.items():
            d=len(a)-1
            if n-d<3:continue
            trials+=1
            s=residual(seq,a);l,b=bm_last(s)
            if len(s)-2*l<1:continue
            k=tuple(mul(a,b));order=len(k)-1
            if order!=d+l or any(residual(seq,k)):continue
            proposals.append((len(s)-2*l,support,-order,k,'composed'))
        if proposals:
            p=max(proposals,key=lambda x:x[:3]);return p[3],p[4],trials
    if mode=='every' or n>2*L or n==STAGES[-1]:return c,'bm',trials
    return None,'none',trials


def run(rows):
    whole,atoms=factor_bank(rows)
    # At most eight most frequent atoms, determined only from train.
    # Whole bank remains available for exact template reuse; atom scan capped to 8.
    atoms=dict(atoms.most_common(8))
    report={'id':'LTS-GYM-03-navigation','whole_library_size':len(whole),'atom_library_size':len(atoms),'atoms':[{'c':[str(v) for v in a],'training_support':s} for a,s in atoms.items()], 'splits':{},'actual_pocket_goblin':False,'lean_compiled':False}
    report['gated_status']='exploratory after inspection of fresh test; requires new confirmation'
    for split in ('dev','test'):
        group=[r for r in rows if r['split']==split]
        # Exact verifier receives the hidden generating definition only after candidate submission.
        certs=[generating_certificate(r['rows']) for r in group]
        report['splits'][split]={'n':len(group),'whole_signature_overlap':sum(tuple(F(v) for v in r['coefficients']) in whole for r in group),'policies':{}}
        for mode in ('every','overdetermined','whole','composed','gated'):
            start=time.process_time(); calls=terms=success=trials=0;solved=Counter(); rejected=Counter()
            for row,cert in zip(group,certs):
                known_order=row['order'] # evaluator only: minimum via full prefix + global certificate
                for n in STAGES:
                    c,source,t=propose(row['prefix'][:n],whole,atoms,mode)
                    trials+=t
                    if c is None:continue
                    calls+=1
                    if len(c)-1==known_order and verify(cert,len(c)-1,c):
                        success+=1;solved[source]+=1;break
                    rejected[source]+=1
                    # Final stage has a guaranteed exact BM fallback even if retrieval proposed a longer recurrence.
                    if n==STAGES[-1] and source!='bm':
                        L,c=bm_last(row['prefix']);calls+=1
                        if L==known_order and verify(cert,L,c):success+=1;solved['bm_fallback']+=1
                terms+=n
            report['splits'][split]['policies'][mode]={'success':success,'mean_terms':terms/len(group),'mean_verifier_calls':calls/len(group),'candidate_library_trials':trials,'cpu_seconds':round(time.process_time()-start,4),'solved_by':dict(solved),'rejected_by':dict(rejected)}
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('evaluator',type=Path);p.add_argument('--out',type=Path);a=p.parse_args()
    r=run([json.loads(s) for s in a.evaluator.read_text().splitlines()]);s=json.dumps(r,indent=2)+'\n'
    if a.out:a.out.write_text(s)
    print(s,end='')
