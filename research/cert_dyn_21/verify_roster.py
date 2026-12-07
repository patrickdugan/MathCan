"""Independent exact-cover roster verification, before loading the TRM.

The generator uses Sudoku bit masks and DFS. This verifier uses exact
cover of 324 independent constraints and stops after two solutions.
No model outputs are used for roster selection or acceptance.
"""
import copy
import hashlib
import json
from pathlib import Path

def columns(i,d):
    r,c=divmod(i,9)
    b=3*(r//3)+c//3
    d-=1
    return (i,81+9*r+d,162+9*c+d,243+9*b+d)

def exact_cover(board,limit=2):
    if len(board)!=81 or any(x not in ".123456789" for x in board):
        raise ValueError("board format")
    rows={}
    active={i:set() for i in range(324)}
    for i,x in enumerate(board):
        for d in range(1,10) if x=="." else (int(x),):
            rid=9*i+d-1
            rows[rid]=columns(i,d)
            for c in rows[rid]:
                active[c].add(rid)
    results=[]
    def visit(a,chosen):
        if len(results)>=limit:
            return
        if not a:
            sol=["."]*81
            for rid in chosen:
                i,d=divmod(rid,9)
                sol[i]=str(d+1)
            results.append("".join(sol))
            return
        c=min(a,key=lambda c:(len(a[c]),c))
        for rid in sorted(a[c]):
            cs=rows[rid]
            blocked=set().union(*(a[v] for v in cs))
            visit({v:rs-blocked for v,rs in a.items() if v not in cs},chosen+[rid])
            if len(results)>=limit:
                break
    visit(active,[])
    return results

def validate_entry(entry):
    b,s=entry["board"],entry["solution"]
    if len(b)!=81 or any(c not in ".123456789" for c in b):
        raise ValueError("invalid board")
    if len(s)!=81 or any(c not in "123456789" for c in s):
        raise ValueError("invalid solution")
    if sum(c!="." for c in b)!=entry["clues"]:
        raise ValueError("clue count")
    if entry["cells"]!=[i for i,c in enumerate(b) if c=="."][:8] or len(entry["cells"])!=8:
        raise ValueError("frozen blank-cell roster")
    if entry["unique_solutions"]!=1:
        raise ValueError("declared uniqueness")
    if exact_cover(b)!=[s]:
        raise ValueError("independent uniqueness or solution mismatch")

def validate_roster(data):
    if data["schema"]!="cert-dyn-21-roster-v1" or len(data["roots"])!=6:
        raise ValueError("roster size")
    if [e["id"] for e in data["roots"]]!=[f"fresh-{i:02d}" for i in range(1,7)]:
        raise ValueError("root ids")
    if [e["seed"] for e in data["roots"]]!=[str(2026120700+i) for i in range(1,7)]:
        raise ValueError("seeds")
    if [e["clues"] for e in data["roots"]]!=list(range(30,36)):
        raise ValueError("clue roster")
    if len({e["board"] for e in data["roots"]})!=6 or len({e["solution"] for e in data["roots"]})!=6:
        raise ValueError("duplicate root")
    for e in data["roots"]:
        validate_entry(e)

def check(path):
    raw=path.read_bytes()
    data=json.loads(raw)
    validate_roster(data)
    rejects=0
    for e in data["roots"]:
        mutations=[]
        x=copy.deepcopy(e)
        x["solution"]=str(1+int(x["solution"][0])%9)+x["solution"][1:]
        mutations.append(x)
        x=copy.deepcopy(e);x["cells"][1]=x["cells"][0];mutations.append(x)
        x=copy.deepcopy(e);x["cells"][0]=next(i for i,c in enumerate(e["board"]) if c!=".");mutations.append(x)
        x=copy.deepcopy(e);x["clues"]+=1;mutations.append(x)
        for x in mutations:
            try:
                validate_entry(x)
            except ValueError:
                rejects+=1
            else:
                raise AssertionError("mutant accepted")
    assert len(exact_cover("."*81))==2
    assert exact_cover("11"+"."*79)==[]
    print(json.dumps({"schema":"cert-dyn-21-roster-audit-v1",
          "roster_sha256":hashlib.sha256(raw).hexdigest(),
          "unique_roots":6,"frozen_blank_cells":48,"mutations_rejected":rejects,
          "ambiguity_control_solutions_capped":2,"inconsistent_control_solutions":0},
          sort_keys=True))

if __name__=="__main__":
    check(Path(__file__).with_name("roster.json"))
