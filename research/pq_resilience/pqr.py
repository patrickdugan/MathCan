"""Finite PQ-resilience oracles. No live cryptanalysis or Bitcoin execution."""
from fractions import Fraction
from itertools import product
from collections import deque
import json
import time
import hashlib

# PQR-01: illustrative integer exponents, not parameters from the papers.
def sample_gate(n, a, demand_exponent, error=Fraction(0), budget=Fraction(1, 10)):
    if n < 2 or min(a, demand_exponent) < 0 or not 0 <= error <= 1:
        raise ValueError('invalid parameters')
    supply, demand = n**a, n**demand_exponent
    return {'supply': supply, 'demand': demand, 'count_ok': supply >= demand,
            'error_bound_ok': min(Fraction(1), demand * error) <= budget}

# PQR-02/07: conditions are abstract sufficient compromise events, not reductions.
DEPENDENCIES = {
    'ml_kem': ('mlwe_key_recovery',),
    'ml_dsa': ('mlwe_signing_key_recovery', 'msis_forgery'),
    'rlwe_fhe': ('rlwe_key_recovery',),
    'schnorr': ('ecdlp',),
    'slh_dsa': ('hash_signature_break',),
    'nova_curve_commitment': ('curve_commitment_break',),
    'transparent_stark': ('hash_commitment_break', 'fri_soundness_break'),
    'curve_wrapped_stark': ('hash_commitment_break', 'fri_soundness_break', 'curve_wrapper_break'),
}
def affected(failures):
    return sorted(k for k, v in DEPENDENCIES.items() if set(v) & set(failures))

# PQR-03: each authorization path is a conjunction; paths are disjunctive.
def attackable(paths, compromised):
    if not paths or any(not p for p in paths):
        raise ValueError('empty policy/path')
    return any(set(p) <= set(compromised) for p in paths)

# PQR-04: illustrative transaction overhead, witness bytes cost one WU each.
SIZES = {'schnorr': 64, 'shrincs_min': 548, 'shrincs_max': 4619,
         'shrincs_fallback': 5777, 'slh_128s': 7856, 'slh_192s': 16224,
         'slh_256s': 29792}
def capacities(overhead=400, block=4_000_000):
    if overhead < 0 or block < 0: raise ValueError('negative weight')
    return {k: {'signature_bytes': v, 'assumed_weight': overhead+v,
                'max_per_block': block//(overhead+v)} for k,v in SIZES.items()}
def sha_proxy(count=100_000):
    start=time.perf_counter(); x=b'PQR04'
    for _ in range(count): x=hashlib.sha256(x).digest()
    return {'calls':count,'seconds':time.perf_counter()-start,'digest':x.hex(),
            'scope':'Python SHA-256 calls only; not signature verification'}

# PQR-05 state: local next, independent durable floor, pending (slot,msg),
# released (slot,msg) pairs, fallback-only. Two slots, two messages.
INIT=(0,0,None,(),False)
def wallet_steps(s, guarded):
    local,floor,pending,seen,fallback=s
    if pending is None and not fallback and local < 2:
        for msg in (0,1):
            yield 'reserve'+str(msg),(local+1,max(floor,local+1),(local,msg),seen,False)
    if pending is not None:
        yield 'emit',(local,floor,None,tuple(sorted(set(seen+(pending,)))),fallback)
    yield 'crash',(local,floor,None,seen,fallback)
    for backup in range(local+1):
        yield 'restore'+str(backup),(backup,floor,None,seen,fallback or (guarded and backup<floor))
def reuse(s):
    seen=s[3]
    return len({i for i,_ in seen}) < len(seen)
def wallet_search(guarded, depth=7):
    q=deque([(INIT,())]); visited={INIT}; witness=None
    while q:
        s,path=q.popleft()
        if reuse(s) and witness is None: witness=path
        if len(path)==depth: continue
        for action,t in wallet_steps(s,guarded):
            if t not in visited:
                visited.add(t); q.append((t,path+(action,)))
    return {'states':len(visited),'reuse_witness':witness}

# PQR-06 toy HTLC: exact preimage binding, disjoint deadline branches.
def settle(now, deadline, preimage_ok, receiver_auth, sender_auth):
    if now < deadline and preimage_ok and receiver_auth: return 'redeem'
    if now >= deadline and sender_auth: return 'refund'
    return 'reject'

# PQR-08 synthetic wallet migration, one input/output transaction per unit.
# Failure happens at the start of a day. At-risk is cumulative newly exposed
# stock, not theft. Migration cannot undo an exposure already counted.
def migrate(stock, days, failure_day, block_weight, tx_weight):
    if min(stock,days,failure_day,block_weight)<0 or tx_weight<=0:
        raise ValueError('invalid migration inputs')
    cap=block_weight//tx_weight; remaining=stock; ever_exposed=0; trace=[]
    for day in range(days):
        if day==failure_day: ever_exposed=remaining
        moved=min(cap,remaining); remaining-=moved
        trace.append({'day':day,'migrated':moved,'remaining':remaining,
                      'ever_exposed':ever_exposed})
    return trace

def report():
    return {'pqr01': sample_gate(256,3,8),
            'pqr02':affected({'rlwe_key_recovery','mlwe_key_recovery'}),
            'pqr03':{'and_ec_only':attackable([['ec','hash']],{'ec'}),
                     'bypass_ec_only':attackable([['ec','hash'],['ec']],{'ec'})},
            'pqr04':capacities(), 'pqr05':{'guarded':wallet_search(True),'unsafe':wallet_search(False)},
            'pqr06':{str(k):sum(settle(t,1,p,r,s)==k for t,p,r,s in product(range(3),*( (False,True),)*3))
                     for k in ('redeem','refund','reject')},
            'pqr07':affected({'curve_wrapper_break'}),
            'pqr08':{k:migrate(100_000,10,5,4_000_000,v['assumed_weight'])[-1]
                     for k,v in capacities().items()}}
if __name__=='__main__': print(json.dumps(report(),indent=2))
