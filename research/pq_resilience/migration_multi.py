"""Synthetic migration under successive failures; no real funds or chain."""
from collections import Counter
import json

# Each cohort has a single simplified authorization assumption. A failure
# permanently exposes all units then under that assumption. Migration is
# performed only from still-safe sources to a still-safe destination.
# Day budget is a synthetic number of migration transactions.
def simulate(cohorts, failures, budgets, destination='hash'):
    if any(v<0 for v in cohorts.values()) or any(b<0 for b in budgets):
        raise ValueError('negative input')
    stock=Counter(cohorts); failed=set(); exposed=Counter(); trace=[]
    total=sum(stock.values())
    for day,budget in enumerate(budgets):
        for assumption in sorted(set(failures.get(day,()))-failed):
            exposed[assumption]+=stock[assumption]
            failed.add(assumption)
        moved=0
        if destination not in failed:
            # Static order: lexicographic assumption label. No look-ahead.
            for src in sorted(stock):
                if src==destination or src in failed: continue
                units=min(stock[src],budget-moved)
                stock[src]-=units; stock[destination]+=units; moved+=units
        assert sum(stock.values())==total
        trace.append({'day':day,'migrated':moved,'stock':dict(sorted(stock.items())),
                      'exposed':sum(exposed.values()),'failed':sorted(failed)})
    return trace

def report():
    initial={'ec':60000,'lattice':40000,'hash':0}
    failures={2:['lattice'],5:['ec']}
    return {'initial':initial,'failures':failures,'scenarios':{
        'hash_survives':simulate(initial,failures,[4219]*10),
        'hash_fails_later':simulate(initial,{**failures,8:['hash']},[4219]*10)}}
if __name__=='__main__': print(json.dumps(report(),indent=2))
