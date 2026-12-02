"""LTS-GYM-05: local-only OpenAI-compatible recurrence agent qualification.
Run from this directory. Synthetic exact certificates, not Lean proofs.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import ipaddress
import json
import os
from pathlib import Path
import random
import re
import statistics
import time
from urllib.parse import urlsplit
from urllib.request import Request, build_opener, ProxyHandler, HTTPRedirectHandler

from transfer import CAP, term, digest, canonical, generating_certificate, verify, bm_steps
from navigate import bm_last
from cost_nav import prepare_bank, retrieve, solve

ARMS = ('bare', 'verify', 'fit', 'retrieve')
FAMILIES = ('mixed_signed_roots', 'repeated_signed_roots', 'sparse_weighted', 'phase_shifted_poly')
SYSTEM = '''You are investigating an integer sequence. Find the smallest order homogeneous linear recurrence valid for all n >= order. Use backward coefficients [1,c1,...,cL] so a[n]+c1*a[n-1]+...+cL*a[n-L]=0. Coefficients must be integers or rational strings, never floats. Reply with exactly one JSON object, no explanation. Actions: {"action":"observe"} reveals four more terms; {"action":"submit","c":[1,"-3","2"]} submits a recurrence. If enabled, {"action":"fit"} fits the observed prefix, and {"action":"retrieve"} tries a reusable factor. Fit/retrieve only propose a candidate; you must submit it. A prefix fit is not a global proof. Stop at an accepted submission or when the budget expires.'''

class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None

class LocalClient:
    def __init__(self, base, model, timeout):
        u = urlsplit(base)
        if (u.scheme != 'http' or u.username or u.password or u.query or u.fragment
                or u.path.rstrip('/') != '/v1' or not u.hostname):
            raise ValueError('expected http://LOOPBACK:PORT/v1')
        if not ipaddress.ip_address(u.hostname).is_loopback:
            raise ValueError('only numeric loopback IPs are allowed')
        self.base, self.model, self.timeout = base.rstrip('/'), model, timeout
        self.opener = build_opener(ProxyHandler({}), NoRedirect())
        self.headers = {'Content-Type':'application/json'}
        if os.environ.get('LTS_LOCAL_API_KEY'):
            self.headers['Authorization'] = 'Bearer '+os.environ['LTS_LOCAL_API_KEY']

    def request(self, path, body=None):
        req = Request(self.base+path, data=None if body is None else json.dumps(body).encode(), headers=self.headers)
        with self.opener.open(req, timeout=self.timeout) as r:
            data = r.read(2_000_001)
        if len(data) > 2_000_000:
            raise ValueError('oversized response')
        return json.loads(data)

    def preflight(self):
        ids = [m['id'] for m in self.request('/models')['data']]
        if self.model not in ids:
            raise ValueError('requested model ID absent from /models')
        return ids

    def chat(self, messages, cap, seed):
        start = time.perf_counter()
        r = self.request('/chat/completions', {'model':self.model, 'messages':messages,
            'max_tokens':cap, 'temperature':0, 'seed':seed, 'stream':False})
        usage = r.get('usage', {})
        p, c = usage.get('prompt_tokens'), usage.get('completion_tokens')
        if type(p) is not int or p < 0 or type(c) is not int or not 0 <= c <= cap:
            raise ValueError('missing or invalid server token usage')
        msg = r['choices'][0]['message'].get('content')
        if not isinstance(msg, str):
            msg = ''
        return msg, p, c, (time.perf_counter()-start)*1000


def load_rows(path):
    return [json.loads(s) for s in Path(path).read_text().splitlines() if s.strip()]


def freeze(previous, count=12):
    if count < 1 or count > 100:
        raise ValueError('count per family must be 1..100')
    seen = {tuple(r['prefix']) for r in previous}
    out = []
    for family in FAMILIES:
        rng = random.Random('LTS-GYM-05-20261130/'+family)
        while sum(r['family']==family for r in out) < count:
            p = rng.choice([2,3,4]); r,t = rng.sample([2,3,5,7],2)
            c = lambda: rng.choice(tuple(range(-6,0))+tuple(range(1,7)))
            if family == 'mixed_signed_roots':
                rows = [[(c(),0,-r),(c(),0,-t),(c(),0,1)] for _ in range(p)]
            elif family == 'repeated_signed_roots':
                rows = [[(c(),1,-r),(c(),1,t)] for _ in range(p)]
            elif family == 'sparse_weighted':
                rows = [[(c(),1,r),(c(),0,1)] if j%2==0 else [] for j in range(p)]
            else:
                rows = [[(c(),2,1),(c(),0,-r if j%2 else t)] for j in range(p)]
            seq = tuple(term(rows,n) for n in range(CAP))
            if seq in seen:
                continue
            L,k = list(bm_steps(seq))[-1]
            cert = generating_certificate(rows)
            if not L or not verify(cert,L,k):
                raise AssertionError('invalid generated recurrence')
            bad = list(k); bad[-1] += 1
            assert not verify(cert,L,bad)
            seen.add(seq)
            out.append({'id':digest(rows),'family':family,'rows':rows,'prefix':list(seq),
                        'order':L,'coefficients':[str(x) for x in k]})
    return out


def parse_action(raw, arm):
    if len(raw)>16_384:
        raise ValueError('oversized action')
    a=json.loads(raw)
    if type(a) is not dict or type(a.get('action')) is not str:
        raise ValueError('invalid action object')
    enabled={'observe','submit'} | ({'fit'} if arm in ('fit','retrieve') else set()) | ({'retrieve'} if arm=='retrieve' else set())
    act=a['action']
    if act not in enabled or set(a)!=({'action','c'} if act=='submit' else {'action'}):
        raise ValueError('action unavailable or extra fields')
    if act=='submit':
        c=a['c']
        if type(c) is not list or not 2<=len(c)<=CAP+1:
            raise ValueError('coefficient count')
        if any(type(x) not in (int,str) or len(str(x))>256 or not re.fullmatch(r'[+-]?[0-9]+(?:/[1-9][0-9]*)?',str(x)) for x in c):
            raise ValueError('invalid coefficient type or size')
        c=tuple(Fraction(x) for x in c)
        if c[0]!=1 or c[-1]==0:
            raise ValueError('require normalized nonzero trailing coefficient')
        a['c']=c
    return a


def candidate_text(c):
    return None if c is None else [str(x) for x in c]


def run_episode(row, bank, arm, client, seed=0, max_calls=20, max_tokens=4096, per_call=512):
    if arm not in ARMS:
        raise ValueError(arm)
    cert=generating_certificate(row['rows']) # evaluator only
    n=8; calls=responses=prompt=completion=verifies=fit_calls=retrieval_calls=0
    infer_ms=verify_ms=fit_ms=retrieval_ms=0.0
    accepted=False; status='budget_exhausted'; events=[]
    allowed=['observe','submit'] + (['fit'] if arm in ('fit','retrieve') else []) + (['retrieve'] if arm=='retrieve' else [])
    feedback={'status':'start'}
    while calls < max_calls and completion < max_tokens:
        state={'allowed':allowed,'observed':[str(x) for x in row['prefix'][:n]],'cap':CAP,
               'calls_left':max_calls-calls,'completion_tokens_left':max_tokens-completion,'last_result':feedback}
        msgs=[{'role':'system','content':SYSTEM},{'role':'user','content':canonical(state)}]
        calls+=1
        try:
            raw,p,c,ms=client.chat(msgs,min(per_call,max_tokens-completion),seed)
            responses+=1
        except Exception as exc:
            status='transport_or_usage_error:'+type(exc).__name__;break
        prompt+=p;completion+=c;infer_ms+=ms
        try:
            action=parse_action(raw,arm)
        except (ValueError,TypeError,ZeroDivisionError,OverflowError):
            feedback={'status':'invalid_action'};events.append({'action':'invalid','n':n});continue
        act=action['action'];event={'action':act,'n':n}
        if act=='observe':
            n=min(CAP,n+4);feedback={'status':'observed','n':n}
        elif act=='fit':
            fit_calls+=1;start=time.process_time_ns();_,k=bm_last(row['prefix'][:n]);fit_ms+=(time.process_time_ns()-start)/1e6
            feedback={'status':'candidate','c':candidate_text(k)}
        elif act=='retrieve':
            retrieval_calls+=1;start=time.process_time_ns();k,source=retrieve(row['prefix'][:n],*bank,'modular_atoms_only',Counter());retrieval_ms+=(time.process_time_ns()-start)/1e6
            feedback={'status':'candidate' if k else 'no_candidate','c':candidate_text(k),'source':source}
        else:
            k=action['c'];verifies+=1;start=time.process_time_ns()
            # Exact global certificate plus evaluator-only minimality label. No hidden coefficients returned.
            valid=verify(cert,len(k)-1,k);accepted=valid and len(k)-1==row['order'];verify_ms+=(time.process_time_ns()-start)/1e6
            event.update({'c':candidate_text(k),'accepted':accepted})
            if accepted:status='accepted'
            elif arm=='bare':status='final_rejected'
            else:feedback={'status':'rejected'}
            if accepted or arm=='bare':events.append(event);break
        events.append(event)
    return {'id':row['id'],'family':row['family'],'arm':arm,'seed':seed,'ok':accepted,'status':status,
            'terms':n,'model_calls':calls,'successful_responses':responses,'prompt_tokens':prompt,'completion_tokens':completion,'inference_wall_ms':infer_ms,
            'verifier_calls':verifies,'verifier_cpu_ms':verify_ms,'fit_calls':fit_calls,'fit_cpu_ms':fit_ms,
            'retrieval_calls':retrieval_calls,'retrieval_cpu_ms':retrieval_ms,'events':events}


def summarize(rows):
    fields=('terms','model_calls','successful_responses','prompt_tokens','completion_tokens','inference_wall_ms','verifier_calls','verifier_cpu_ms','fit_calls','fit_cpu_ms','retrieval_calls','retrieval_cpu_ms')
    return {'n':len(rows),'success':sum(r['ok'] for r in rows),'status_counts':dict(Counter(r['status'] for r in rows)),
            **{'mean_'+k:statistics.mean(r[k] for r in rows) for k in fields}}


def write_json(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n')


def main():
    p=argparse.ArgumentParser();p.add_argument('--original',type=Path,required=True);p.add_argument('--confirm',type=Path,required=True);p.add_argument('--previous-fresh',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--count-per-family',type=int,default=12);p.add_argument('--live',action='store_true');p.add_argument('--base-url',default='http://127.0.0.1:8080/v1');p.add_argument('--model');p.add_argument('--arms',nargs='+',choices=ARMS,default=list(ARMS));p.add_argument('--seed',type=int,default=0);p.add_argument('--max-calls',type=int,default=20);p.add_argument('--max-tokens',type=int,default=4096);p.add_argument('--per-call',type=int,default=512);p.add_argument('--timeout',type=float,default=120);a=p.parse_args()
    if min(a.max_calls,a.max_tokens,a.per_call)<=0: p.error('positive budgets required')
    if a.live and not a.model:p.error('--live requires exact --model from /v1/models')
    a.out.mkdir(parents=True,exist_ok=True)
    original,confirm,previous=map(load_rows,(a.original,a.confirm,a.previous_fresh))
    fresh=freeze(original+confirm+previous,a.count_per_family);bank=prepare_bank([r for r in original if r['split']=='train'])
    private=''.join(canonical(r)+'\n' for r in fresh);(a.out/'private_evaluator.jsonl').write_text(private)
    frozen={'dataset_sha256':hashlib.sha256(private.encode()).hexdigest(),'tasks':len(fresh),'families':FAMILIES,'arms':a.arms,'seed':a.seed,'max_calls':a.max_calls,'max_completion_tokens':a.max_tokens,'per_call_cap':a.per_call,'model_requested':a.model,'prior_files_sha256':{key:hashlib.sha256(path.read_bytes()).hexdigest() for key,path in [('original',a.original),('confirm',a.confirm),('previous_fresh',a.previous_fresh)]}}
    write_json(a.out/'frozen.json',frozen)
    baseline={}
    for mode in ('every','overdetermined','modular_atoms_only'):
        rs=[solve(r,generating_certificate(r['rows']),bank,mode) for r in fresh]
        baseline[mode]={'success':sum(r['ok'] for r in rs),'n':len(rs),'mean_terms':statistics.mean(r['terms'] for r in rs),'mean_verifier_calls':statistics.mean(r['calls'] for r in rs),'mean_cpu_ms':statistics.mean(r['cpu_ms'] for r in rs)}
    receipt={'id':'LTS-GYM-05','frozen':frozen,'baseline':baseline,'live':{},'live_attempted':a.live,'real_model_calls':0,'successful_model_responses':0,'lean_compiled':False,'status':'symbolic_only'}
    if a.live:
        try:
            client=LocalClient(a.base_url,a.model,a.timeout);receipt['server_model_ids']=client.preflight()
        except Exception as e:
            receipt['status']='blocked_preflight:'+type(e).__name__;write_json(a.out/'receipt.json',receipt);print(json.dumps(receipt,indent=2));raise SystemExit(2)
        for arm in a.arms:
            records=[]
            with (a.out/(arm+'_events.jsonl')).open('w') as f:
                for row in fresh:
                    r=run_episode(row,bank,arm,client,a.seed,a.max_calls,a.max_tokens,a.per_call);records.append(r);f.write(canonical(r)+'\n');f.flush()
            receipt['live'][arm]=summarize(records);receipt['real_model_calls']+=sum(r['model_calls'] for r in records);receipt['successful_model_responses']+=sum(r['successful_responses'] for r in records)
            write_json(a.out/'receipt.json',receipt)
        receipt['status']='live_completed_with_status_counts'
    write_json(a.out/'receipt.json',receipt);print(json.dumps(receipt,indent=2))

if __name__=='__main__':main()
