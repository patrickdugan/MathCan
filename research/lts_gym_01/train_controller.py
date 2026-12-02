"""Small CPU recurrent stop-policy proxy, not the DataGoblin TRM/LDT implementation."""
import argparse
import json
from pathlib import Path
import statistics
import time

import torch
from torch import nn
from transfer import STAGES, score


class Controller(nn.Module):
    def __init__(self):
        super().__init__()
        self.cell = nn.GRUCell(6, 16)
        self.head = nn.Linear(16, 1)

    def forward(self, x):
        h = x.new_zeros((x.shape[0], 16))
        logits = []
        for step in x.unbind(1):
            h = self.cell(step, h)
            logits.append(self.head(h).squeeze(-1))
        return torch.stack(logits, dim=1)


def tensorize(rows):
    return (torch.tensor([r['features'] for r in rows], dtype=torch.float32),
            torch.tensor([r['valid'] for r in rows], dtype=torch.float32))


def choices_at(probs, threshold):
    return [next((i for i, p in enumerate(row) if p >= threshold), len(STAGES)-1) for row in probs]


def evaluate(rows, probs, threshold):
    return score(rows, choices_at(probs, threshold))


def verify_retry(rows, choices):
    # Post-hoc exploration: assumes exact certificate verifier available at each request.
    stops=[]
    for r,i in zip(rows,choices):
        stops.append(next((j for j in range(i,len(STAGES)) if r['valid'][j]),len(STAGES)-1))
    return dict(score(rows,stops),mean_verifier_calls=round(sum(j-i+1 for i,j in zip(choices,stops))/len(rows),4))


def run(data, seeds=8):
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    start=time.perf_counter()
    rows=[json.loads(s) for s in Path(data).read_text().splitlines()]
    train,dev,test=([r for r in rows if r['split']==split] for split in ('train','dev','test'))
    assert set(r['family'] for r in train).isdisjoint(r['family'] for r in dev+test)
    assert set(r['family'] for r in dev).isdisjoint(r['family'] for r in test)
    tx,ty=tensorize(train)
    dx,_=tensorize(dev)
    ex,_=tensorize(test)
    results=[]
    for seed in range(seeds):
        torch.manual_seed(seed)
        model=Controller()
        opt=torch.optim.AdamW(model.parameters(), lr=0.015)
        for _ in range(120):
            opt.zero_grad()
            loss=nn.functional.binary_cross_entropy_with_logits(model(tx),ty)
            loss.backward()
            opt.step()
        with torch.no_grad():
            dp=model(dx).sigmoid().tolist()
            ep=model(ex).sigmoid().tolist()
        candidates=[]
        for t in (.5,.6,.7,.8,.85,.9,.95,.975,.99,.995,.999,1.0):
            d=evaluate(dev,dp,t)
            candidates.append((d['success'],-d['mean_terms'],t,d))
        _,_,threshold,dev_score=max(candidates,key=lambda x:x[:3])
        results.append({'seed':seed,'threshold':threshold,'train_loss':round(loss.item(),6),
                        'dev':dev_score,'test':evaluate(test,ep,threshold),
                        'test_verify_retry_posthoc':verify_retry(test,choices_at(ep,threshold))})
    baselines={}
    for label,group in [('dev',dev),('test',test)]:
        # Prefix sufficiently overdetermined heuristic; no verifier oracle at stop time.
        over=[next((i for i,f in enumerate(r['features']) if f[-1]>0),len(STAGES)-1) for r in group]
        stable=[next((i for i,v in enumerate(r['stable']) if v),len(STAGES)-1) for r in group]
        baselines[label]={'overdetermined':score(group,over),'stable2':score(group,stable),
                          'fixed64':score(group,[len(STAGES)-1]*len(group)),
                          'oracle_lower_bound':score(group,[r['valid'].index(True) for r in group]),
                          'verify_every_stage':verify_retry(group,[0]*len(group)),
                          'overdetermined_verify_retry':verify_retry(group,over)}
    return {'id':'LTS-GYM-02-controller','architecture':'GRUCell(6,16)+Linear(16,1)',
            'parameters':sum(p.numel() for p in model.parameters()),'seeds':results,
            'mean_test_success':statistics.mean(x['test']['success'] for x in results),
            'mean_test_terms':statistics.mean(x['test']['mean_terms'] for x in results),
            'posthoc_retry_mean_success':statistics.mean(x['test_verify_retry_posthoc']['success'] for x in results),
            'posthoc_retry_mean_terms':statistics.mean(x['test_verify_retry_posthoc']['mean_terms'] for x in results),
            'posthoc_retry_mean_verifier_calls':statistics.mean(x['test_verify_retry_posthoc']['mean_verifier_calls'] for x in results),
            'baselines':baselines,'elapsed_seconds':round(time.perf_counter()-start,3),
            'torch_version':torch.__version__,'device':'cpu','actual_DataGoblin_TRM':False,
            'actual_LDT':False,'lean_compiled':False,'llm_rollouts':0}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('evaluator');p.add_argument('--out',type=Path)
    a=p.parse_args();r=run(a.evaluator);s=json.dumps(r,indent=2)+'\n'
    if a.out:a.out.write_text(s)
    print(s,end='')
