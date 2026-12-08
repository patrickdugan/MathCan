"""One producer per root, eleven independently capped consumers.

Charge the full measured producer wall time to every consumer path.
The board-wide shared cost is reported separately and can exceed 25 s.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

from radius_ledger import CAP_NS,groups,audit,RADII

ROSTER=Path(__file__).resolve().parents[1]/"cert_dyn_21"/"roster.json"
ROSTER_SHA="e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159"
CHECKPOINT_SHA="932b5e0df4e90021c21a064d4e716154086c46fda7afa676ea294484a30e38c3"
SOURCE_COMMIT="d93fb15ec5d9e87caefb5a7c8c983d982ef08e6c"
WORKER=Path(__file__).with_name("native_radius_board.py")

def read_json(path):
    return json.loads(path.read_text()) if path.is_file() else None

def atomic_json(path,data):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    os.replace(tmp,path)

def hash_file(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for data in iter(lambda:f.read(1<<20),b""):
            h.update(data)
    return h.hexdigest()

def run_limited(cmd,limit_ns,log):
    if limit_ns<=0:
        return {"status":"not_admitted","returncode":None,"wall_ns":0}
    start=time.monotonic_ns()
    with log.open("wb") as out:
        try:
            p=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT,
                             timeout=limit_ns/1e9,check=False)
            rc=p.returncode
            status="completed" if rc==0 else "process_failed"
        except subprocess.TimeoutExpired:
            rc=124
            status="timeout"
    wall=time.monotonic_ns()-start
    if status=="completed" and wall>limit_ns:
        status="over_budget"
    return {"status":status,"returncode":rc,"wall_ns":wall}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--root",type=int,choices=range(6),required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--radius",type=int,choices=RADII,required=True)
    args=ap.parse_args()
    args.work=args.work.resolve()
    args.work.mkdir(parents=True,exist_ok=False)
    if hash_file(ROSTER)!=ROSTER_SHA:
        raise ValueError("frozen roster")
    entry=json.loads(ROSTER.read_text())["roots"][args.root]
    start=time.monotonic_ns()
    common=[str(args.checkpoint.resolve()),str(args.source_root.resolve()),
            "--root",str(args.root),"--work",str(args.work),"--radius",str(args.radius)]
    run=run_limited([sys.executable,str(WORKER),"produce",*common],CAP_NS,args.work/"producer.log")
    p=read_json(args.work/"producer.json")
    result={"schema":"cert-dyn-29-full-board-v1","root_index":args.root,
            "root_id":entry["id"],"roster_sha256":ROSTER_SHA,
            "target_visit":12,"radius_grid":args.radius,"operand_radius":args.radius/(1<<30),
            "region_kind":"rn_even_fp32_operands",
            "producer_process":run,"producer":p,"groups":[],"status":"producer_pending"}
    def save():
        result["orchestration_wall_ns"]=time.monotonic_ns()-start
        atomic_json(args.work/"board_receipt.json",result)
    if run["status"]!="completed" or not p or p.get("status")!="completed":
        result.update(status="producer_not_admitted",certified_cells=0,planned_cells=81,
                      full_board_certified=False,completed_groups=0)
        save()
        print(json.dumps({k:result[k] for k in ("schema","root_index","root_id","status",
              "producer_process","certified_cells","planned_cells","full_board_certified","completed_groups")},indent=2))
        if run["status"]=="process_failed":
            raise RuntimeError("producer failed; see retained log")
        return
    if p["roster_sha256"]!=ROSTER_SHA or p["model"]["checkpoint_sha256"]!=CHECKPOINT_SHA or p["model"]["source_commit"]!=SOURCE_COMMIT:
        raise ValueError("producer input custody")
    if hash_file(args.work/"capture.npz")!=p["archive_sha256"]:
        raise ValueError("producer archive custody")
    ps=hash_file(args.work/"producer.json")
    result["producer_sha256"]=ps
    result["status"]="readouts_running"
    save()
    pn=run["wall_ns"]
    remaining=CAP_NS-pn
    for g,cells in enumerate(groups()):
        attempt=run_limited([sys.executable,str(WORKER),"consume",*common,
                             "--group",str(g)],remaining,args.work/f"group_{g:02d}.log")
        r=read_json(args.work/f"group_{g:02d}.json")
        status=attempt["status"]
        if status=="completed":
            if r is None:
                status="missing_receipt"
            elif r.get("status")=="overflow_rejected":
                status="overflow_rejected"
            elif r.get("status")!="completed":
                status="missing_receipt"
        item={**attempt,"status":status,"group":g,"cells":cells,
              "path_ns":pn+attempt["wall_ns"],"receipt":r}
        result["groups"].append(item)
        save()
    # Recheck the exact producer manifest and archive after every consumer.
    if hash_file(args.work/"producer.json")!=ps or hash_file(args.work/"capture.npz")!=p["archive_sha256"]:
        raise ValueError("shared input changed")
    outcome=audit(p,ps,pn,result["groups"],entry,args.radius)
    result["group_attempts"]=result["groups"]
    result.update(outcome,status="completed")
    save()
    brief={k:v for k,v in result.items() if k not in ("producer","rows","groups","group_attempts")}
    brief["producer"]={k:p[k] for k in ("root_id","input_box_sha256","output_box_sha256",
        "archive_sha256","center_box_sha256","output_width","upstream_seconds","native_solution_agreement",
        "backend","peak_rss_kib","bridge","bridge_sha256")}
    brief["groups"]=outcome["groups"]
    # Keep all actual per-cell lower signs and complete readout diagnostics
    # in the board receipt and per-group JSON files in the CI artifact.
    print(json.dumps(brief,indent=2))
    assert not any(x["status"] in ("process_failed","missing_receipt") for x in outcome["groups"])

if __name__=="__main__":
    main()
