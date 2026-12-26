"""Export compressed proof objects from the existing Python isolation solver.

The independent Node checker reconstructs parity lanes, scaled differences,
tail inequalities, endpoint signs and coverage. This exporter is untrusted.
"""
from itertools import product
from pathlib import Path
import json
import subprocess

from skolem_dominance import certify, lanes
from skolem_isolation import Budget, difference, finite_runs, solve
from skolem_polynomial import append_run


def proof_node(lane):
    tail = certify(lane)
    runs = finite_runs(lane, 0, tail.start-1, Budget())
    child = None
    pieces = runs
    if any(a < b for a,b,_ in runs):
        child, child_runs = proof_node(difference(lane))
        # Partition each parent run by child boundaries. At a cut the
        # inter-piece edge is not needed: each piece is independently proved.
        pieces = []
        j = 0
        for a,b,s in runs:
            k = a
            while k <= b:
                while child_runs[j][1] is not None and child_runs[j][1] < k:
                    j += 1
                ca, cb, _ = child_runs[j]
                if ca > k:
                    raise ArithmeticError("child coverage gap")
                end = b if cb is None else min(b,cb)
                pieces.append((k,end,s))
                k = end+1
        if not any(a<b for a,b,_ in pieces):
            child = None
    full = list(runs)
    append_run(full,tail.start,None,tail.sign)
    return {
        "tail":{"start":str(tail.start),"sign":tail.sign,"m":str(tail.m)},
        "pieces":[[str(a),str(b),s] for a,b,s in pieces],
        "child":child,
    }, full


def encode_runs(runs):
    return [[str(a), None if b is None else str(b),s] for a,b,s in runs]


def export_case(terms, case_id):
    terms = tuple((r,tuple(p)) for r,p in terms)
    original = solve(terms)
    if not original["complete"]:
        raise ValueError("the production solver did not complete")
    roots = [proof_node(g) for g in lanes(terms)]
    expected = [encode_runs(x["runs"]) for x in original["lanes"]]
    if expected != [encode_runs(r) for _,r in roots]:
        raise ArithmeticError("exporter disagrees with production solver")
    payload = {"id":case_id,
               "terms":[[str(r),[str(c) for c in p]] for r,p in terms],
               "proof":{"schema":"alpoge41-trace-v1","lanes":[p for p,_ in roots]}}
    truth = {k:original[k] for k in ("has_zero","nonnegative","ultimately_nonnegative")}
    truth["runs"] = expected
    return payload, truth


def integration():
    cases = []
    for r,s,a,b in product((-3,2),(-2,3),(-1,0,1),(-1,0,1)):
        cases.append(((r,(a,1)),(s,(b,-1))))
    cases += [(), ((2,(1,2)),(-2,(-1,-2)),(1,(0,))),
              ((3,(4,)),(3,(-4,))), ((-2,(1,)),(2,(1,)),(1,(-1,)))]
    for i in (20,40,80,160):
        b=2**i
        cases.append(((b+1,(1,)),(b,(-1,0,1)),(-b,(0,-2))))
    for i in (20,40,80,160,512):
        b=2**i
        cases.append(((b+1,(1,)),(b,(-2,))))
    records=[export_case(terms,str(i)) for i,terms in enumerate(cases)]
    wire="".join(json.dumps(payload,separators=(",",":"))+"\n" for payload,_ in records)
    cli=Path(__file__).with_name("trace_cli.mjs")
    p=subprocess.run(["node",str(cli)],input=wire,text=True,capture_output=True,
                     check=True,timeout=180)
    received=[json.loads(line) for line in p.stdout.splitlines() if line.strip()]
    assert len(received)==len(records)
    for (payload,expected),response in zip(records,received):
        assert response["id"]==payload["id"] and response["ok"],response
        assert all(response["result"][k]==v for k,v in expected.items()),payload["id"]
    # An unfinished production run must never be exported as complete.
    # export_case uses default budgets, so check this policy at its boundary
    # through the production solver's explicit zero-query negative control.
    out=solve(((2**160+1,(1,)),(2**160,(-2,))),Budget(queries=0))
    assert not out["complete"] and out["has_zero"] is None
    print(json.dumps({"schema":"alpoge41-trace-integration-v1",
        "cases":len(records),"huge_cases":9,"complete_matches":len(received),
        "largest_input_and_proof_bytes":max(len(json.dumps(x,separators=(",",":"))) for x,_ in records),
        "scope":"actual Python isolation output cross-checked by independent Node verifier"},
        sort_keys=True,indent=2))


if __name__=="__main__":
    integration()
