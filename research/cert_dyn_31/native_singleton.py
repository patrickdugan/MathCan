"""Re-evaluate one frozen solution digit on the *archived* DYN-30 image.

No new native trajectory or upstream enclosure is computed. Reuse the
parent numerical implementation and full input/model custody checks.
The existing per-group correction budget is concentrated on one cell.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"cert_dyn_30"))
from native_radius_board import (base,LinkGrid,regrid,assert_box,contains,box_digest,
    BudgetGrid,certify_final,init_model,model_identity,load_archive,root_entry,
    sha,atomic_json,bridge,bridge_digest,ROSTER_SHA,VISIT,GRID,WIDE)

def consume(args,entry):
    start=time.monotonic()
    torch,model,_=init_model(args)
    path=args.work/"producer.json"
    p=json.loads(path.read_text())
    if sha(path)!=args.producer_sha or p["schema"]!="cert-dyn-30-producer-v1":
        raise ValueError("archived producer custody")
    if p["status"]!="completed" or p["root_id"]!=entry["id"] or p["root_index"]!=args.root:
        raise ValueError("producer root/status")
    if (p["roster_sha256"],p["target_visit"],p["radius_grid"],p["grid_bits"],p["wide_bits"])!=(ROSTER_SHA,VISIT,args.radius,GRID,WIDE):
        raise ValueError("producer region protocol")
    if p["region_kind"]!="rn_even_fp32_operands":
        raise ValueError("region kind")
    if p["board"]!=entry["board"] or p["solution_digits"]!=[int(d) for d in entry["solution"]]:
        raise ValueError("producer solution")
    identity=model_identity(args,model)
    if identity!=p["model"]:
        atomic_json(args.receipt,{"schema":"cert-dyn-31-singleton-v1","root_id":entry["id"],
            "cell":args.cell,"status":"model_identity_mismatch",
            "producer_sha256":sha(path),"archive_sha256":p["archive_sha256"],
            "expected_model":p["model"],"observed_model":identity})
        return
    a=load_archive(args.work/"capture.npz",p["archive_sha256"])
    coarse=LinkGrid(GRID)
    region=(a["input_lo"],a["input_hi"]);wide=(a["wide_lo"],a["wide_hi"]);image=(a["image_lo"],a["image_hi"])
    for b in (region,wide,image):
        assert_box(b,(97,512))
        if base.magnitude(b)>=base.LIMIT//4:
            raise ValueError("archive magnitude")
    reconstructed,meta=bridge(a["left_operand"],a["right_operand"],a["x0"],args.radius)
    if meta!=p["bridge"] or bridge_digest(meta)!=p["bridge_sha256"] or p["h_injection_call_count"]!=7:
        raise ValueError("injection linkage mismatch")
    if not (contains(region,reconstructed) and contains(reconstructed,region)):
        raise ValueError("initial region mismatch")
    outward=regrid(wide,WIDE,GRID)
    if not (contains(image,outward) and contains(outward,image)):
        raise ValueError("regrid mismatch")
    if (box_digest(region),box_digest(wide),box_digest(image),box_digest(coarse.ingress(a["x0"],0)))!=(
        p["input_box_sha256"],p["wide_output_box_sha256"],p["output_box_sha256"],p["center_box_sha256"]):
        raise ValueError("array digest mismatch")
    if (a["logits"].argmax(-1)+1).tolist()!=p["native_digits"]:
        raise ValueError("native digit mismatch")
    cells=[args.cell]
    base.BOARD=entry["board"];base.CELLS=cells
    selected=[model.puzzle_emb_len+i for i in cells]
    winners=[int(entry["solution"][i])-1 for i in cells]
    rec={"schema":"cert-dyn-31-singleton-v1","root_id":entry["id"],"cell":args.cell,
         "cells":cells,"producer_sha256":sha(path),"archive_sha256":p["archive_sha256"],
         "input_box_sha256":p["input_box_sha256"],"output_box_sha256":p["output_box_sha256"],
         "model":identity,"bridge_sha256":p["bridge_sha256"],"status":"started"}
    def save():
        rec["seconds"]=time.monotonic()-start
        rec["peak_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        atomic_json(args.receipt,rec)
    save()
    try:
        with torch.no_grad():
            result=certify_final(image,model,selected,winners,a["zh"][selected],
                                 a["logits"][cells],BudgetGrid(GRID))
        if result["input_box_sha256"]!=p["output_box_sha256"]:
            raise ValueError("readout image mismatch")
        rec.update(status="completed",readout=result)
    except OverflowError as exc:
        rec.update(status="overflow_rejected",reason=str(exc))
    save()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--root",type=int,choices=range(6),required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--producer-sha",required=True)
    ap.add_argument("--cell",type=int,choices=range(81),required=True)
    ap.add_argument("--receipt",type=Path,required=True)
    args=ap.parse_args()
    args.radius=40
    if args.receipt.exists():
        raise ValueError("existing singleton receipt")
    entry=root_entry(args.root)
    consume(args,entry)

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
