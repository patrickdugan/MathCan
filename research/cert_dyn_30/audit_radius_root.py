"""Reaudit each completed board ledger and compare nested rounded input
boxes only when the archived captures and model identity agree exactly.
No monotonicity assumption on the numerical *output* enclosures.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path
import numpy as np

from radius_ledger import audit,RADII
from radius_lattice import bridge_arrays

ROSTER=Path(__file__).resolve().parents[1]/"cert_dyn_21"/"roster.json"
ROSTER_SHA="e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159"

def sha(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1<<20),b""):
            h.update(b)
    return h.hexdigest()

def box_digest(lo,hi):
    h=hashlib.sha256()
    h.update(json.dumps(list(lo.shape),separators=(",",":")).encode("ascii"))
    for a in (lo,hi):
        h.update(np.ascontiguousarray(a,dtype="<i8").tobytes())
    return h.hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("work",type=Path)
    ap.add_argument("--root",type=int,choices=range(6),required=True)
    args=ap.parse_args()
    assert sha(ROSTER)==ROSTER_SHA
    entry=json.loads(ROSTER.read_text())["roots"][args.root]
    results=[];boxes=[];failure=False
    for r in RADII:
        work=args.work/f"r{r}"
        rc=int((work/"run.status").read_text())
        raw=work/"board_receipt.json"
        if not raw.exists():
            results.append({"radius_grid":r,"status":"missing_receipt","exit_code":rc,
                "certified_cells":0,"full_board_certified":False})
            failure=True
            continue
        d=json.loads(raw.read_text())
        assert d["schema"]=="cert-dyn-30-full-board-v1" and d["root_id"]==entry["id"]
        assert d["radius_grid"]==r and d["roster_sha256"]==ROSTER_SHA
        p=d.get("producer")
        row={"radius_grid":r,"operand_radius":r/(1<<30),
             "status":d["status"],"exit_code":rc,"producer_process":d["producer_process"],
             "certified_cells":0,"full_board_certified":False,"completed_groups":0}
        if rc!=0: failure=True
        if p and p.get("status")=="completed":
            manifest=work/"producer.json";cap=work/"capture.npz"
            assert sha(cap)==p["archive_sha256"] and json.loads(manifest.read_text())==p
            assert p["radius_grid"]==r
            assert p["region_kind"]=="rn_even_fp32_operands"
            assert cap.stat().st_size<=4*1024*1024
            with np.load(cap,allow_pickle=False) as a:
                h,l,x=(a[k] for k in ("left_operand","right_operand","x0"))
                (lo,hi),meta=bridge_arrays(h,l,x,r)
                assert meta==p["bridge"]
                assert np.array_equal(lo,a["input_lo"]) and np.array_equal(hi,a["input_hi"])
                assert box_digest(lo,hi)==p["input_box_sha256"]
                (ref_lo,ref_hi),_=bridge_arrays(h,l,x,32)
                assert bool(np.all(lo<=ref_lo) and np.all(ref_hi<=hi)), "same-capture radius-32 reference excluded"
                row["same_capture_radius32_box_sha256"]=box_digest(ref_lo,ref_hi)
                row["same_capture_radius32_contained"]=True
                row["radius32_nesting_coordinate_checks"]=int(lo.size)
                identity=(meta["left_operand_sha256"],meta["right_operand_sha256"],
                          meta["native_injection_sha256"],p["model"])
                boxes.append((r,identity,lo.copy(),hi.copy()))
            row.update(bridge=p["bridge"],input_box_sha256=p["input_box_sha256"],
                       output_box_sha256=p["output_box_sha256"],capture_sha256=p["archive_sha256"],
                       first_block_width=p["output_width"],center_box_sha256=p["center_box_sha256"],
                       native_solution_agreement=p["native_solution_agreement"],
                       producer_backend=p["backend"])
        if d["status"]=="completed":
            assert p and p["status"]=="completed"
            ps=sha(work/"producer.json")
            assert ps==d["producer_sha256"]
            attempts=d["group_attempts"]
            for item in attempts:
                file=work/f'group_{item["group"]:02d}.json'
                if item["status"]=="completed":
                    assert file.is_file() and json.loads(file.read_text())==item["receipt"]
            a=audit(p,ps,d["producer_process"]["wall_ns"],attempts,entry,r)
            for k in ("certified_cells","completed_groups","full_board_certified","certified_blank_cells",
                      "certified_given_cells","shared_total_wall_ns","max_admitted_path_ns","certified_indices"):
                assert a[k]==d[k]
                row[k]=a[k]
            row["groups"]=a["groups"]
            row["unresolved_evaluated_indices"]=[x["cell"] for x in a["rows"] if not x["certified"]]
            row["evaluated_cells"]=a["evaluated_cells"]
        else:
            assert d.get("certified_cells",0)==0
        results.append(row)
    nesting=[]
    for i in range(len(boxes)):
        for j in range(i+1,len(boxes)):
            a,ai,al,au=boxes[i];b,bi,bl,bu=boxes[j]
            match=ai==bi
            nested=bool(np.all(bl<=al) and np.all(au<=bu)) if match else None
            nesting.append({"smaller_radius_grid":a,"larger_radius_grid":b,
                "same_operand_and_model_identity":match,"nested_input_box":nested,
                "coordinate_checks":int(al.size) if match else 0})
            if match and not nested: failure=True
    out={"schema":"cert-dyn-30-radius-root-v1","root_id":entry["id"],"root_index":args.root,
         "radii_grid":list(RADII),"arms":results,"nesting":nesting,
         "matched_all_three":len(boxes)==3 and all(v["same_operand_and_model_identity"] and v["nested_input_box"] for v in nesting),
         "full_board_radii_grid":[a["radius_grid"] for a in results if a["full_board_certified"]],
         "planned_digits":81*len(RADII),"certified_digits":sum(a["certified_cells"] for a in results)}
    (args.work/"radius_summary.json").write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
    print(json.dumps(out,indent=2))
    if failure:
        raise SystemExit("one or more process/receipt errors or invalid nested boxes")

if __name__=="__main__":
    main()
