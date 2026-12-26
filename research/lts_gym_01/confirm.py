"""Fresh deterministic confirmation of the frozen LTS-GYM-02 stop controller.
No original test rows are used. New grammar families and signed roots.
"""
import argparse
import json
import random
import hashlib
from pathlib import Path
from transfer import CAP, STAGES, term, generating_certificate, verify, bm_steps, digest, canonical
from train_controller import run

FAMILIES = ('signed_affine', 'signed_weighted', 'alternating_sparse', 'phase_cancellation')
COUNT = 30


def make_fresh():
    seen = set()
    seen_prefix = set()
    for fam in FAMILIES:
        rng = random.Random('LTS-GYM-03-frozen-20261130/'+fam)
        for _ in range(COUNT):
            while True:
                p = rng.randint(2,4)
                r = rng.choice([-2,-3,-5,-7])
                t = rng.choice([2,3,5,7])
                c = lambda: rng.choice(tuple(range(-8,0))+tuple(range(1,9)))
                if fam == 'signed_affine':
                    rows = [[(c(),0,r),(c(),0,1)] for j in range(p)]
                elif fam == 'signed_weighted':
                    rows = [[(c(),0,r),(c(),1,r),(c(),0,t)] for j in range(p)]
                elif fam == 'alternating_sparse':
                    rows = [[(c(),0,r)] if j%2==0 else [(c(),1,t),(c(),0,1)] for j in range(p)]
                else:
                    # Exact cancellations across phases can reduce the interleaved denominator.
                    a,b=c(),c()
                    q=rng.choice([2,3,-2,-3])
                    rows = [[(a*q**j,0,q**p),(b,0,1)] for j in range(p)]
                rows = [sorted(row) for row in rows]
                ident=digest(rows)
                prefix = tuple(term(rows,n) for n in range(CAP))
                if ident not in seen and prefix not in seen_prefix:
                    seen.add(ident)
                    seen_prefix.add(prefix)
                    break
            cert=generating_certificate(rows)
            seq=[term(rows,n) for n in range(CAP)]
            candidates=list(bm_steps(seq))
            labels=[verify(cert,L,c) for L,c in candidates]
            features=[]; prev=None; stable=0
            for size,cand in zip(STAGES,candidates):
                order,coeffs=cand
                stable=stable+1 if cand==prev else 0
                width=max(v.numerator.bit_length()+v.denominator.bit_length() for v in coeffs)
                features.append([size/CAP,order/CAP,order/size,min(width,128)/128,min(stable,4)/4,(size-2*order)/CAP])
                prev=cand
            assert labels[-1] and labels==sorted(labels)
            L,c=candidates[-1]; bad=list(c);bad[-1]+=1
            assert not verify(cert,L,bad)
            yield {'split':'test','family':fam,'id':ident,'rows':rows,'prefix':seq,'order':L,'coefficients':[str(v) for v in c], 'features':features,'valid':labels,'stable':[i>0 and x==candidates[i-1] for i,x in enumerate(candidates)]}


def main():
    p=argparse.ArgumentParser();p.add_argument('original');p.add_argument('--out',required=True,type=Path);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    original=[json.loads(s) for s in Path(a.original).read_text().splitlines()]
    train_dev=[r for r in original if r['split'] in ('train','dev')]
    fresh=list(make_fresh())
    assert {r['id'] for r in original}.isdisjoint(r['id'] for r in fresh)
    # Stronger than row-hash disjointness: compare exact 64-term prefixes across cohorts.
    assert {tuple(r['prefix']) for r in original}.isdisjoint(tuple(r['prefix']) for r in fresh)
    assert len({tuple(r['prefix']) for r in fresh})==len(fresh)
    data=a.out/'private_evaluator.jsonl'
    data.write_text(''.join(canonical(r)+'\n' for r in train_dev+fresh))
    frozen_sha=hashlib.sha256(data.read_bytes()).hexdigest()
    result=run(data)
    result.update({'id':'LTS-GYM-03-confirm','new_test_families':FAMILIES,'new_test_tasks':len(fresh),'original_test_used':False,'dataset_sha256':frozen_sha,'certificate_checks':len(fresh)*len(STAGES),'wrong_mutations_rejected':len(fresh),'fresh_prefixes_unique':True,'configuration':'unchanged train_controller.run; threshold via original dev only'})
    (a.out/'confirm_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('seeds',)},indent=2))

if __name__=='__main__':main()
