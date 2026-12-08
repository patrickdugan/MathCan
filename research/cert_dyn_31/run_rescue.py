"""Restore and re-audit the authenticated DYN-30 radius-40 evidence.

Re-evaluate only the frozen complement of the parent's admitted cells.
Each new path is charged the original producer's full wall time plus
the new singleton worker wall time. No previous readout is a numerical
prerequisite for a new singleton; the earlier selection cost is reported.
"""
import argparse
import hashlib
import json
import subprocess
import sys
import time
import zipfile
from pathlib import Path
import numpy as np

from rescue_ledger import audit,parent_audit,CAP_NS,RADIUS
from radius_lattice import bridge_arrays

HERE=Path(__file__).resolve().parent
ROSTER=HERE.parent/"cert_dyn_21"/"roster.json"
ROSTER_SHA="e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159"
SOURCE_COMMIT="d93fb15ec5d9e87caefb5a7c8c983d982ef08e6c"
CHECKPOINT_SHA="932b5e0df4e90021c21a064d4e716154086c46fda7afa676ea294484a30e38c3"
PARENT_COMMIT="824366b1e8dcb154800ea31e5963965c7aaab77d"
PARENT_RUN=47997730610
MAX_ZIP=16*1024*1024
MAX_UNPACKED=32*1024*1024
MAX_NPZ=4*1024*1024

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

def atomic_json(path,data):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    tmp.replace(path)

def restore(zip_path,work,control):
    if zip_path.stat().st_size>MAX_ZIP or sha(zip_path)!=control["artifact_sha256"]:
        raise ValueError("parent ZIP custody")
    dest=work/"parent"
    dest.mkdir()
    with zipfile.ZipFile(zip_path) as z:
        infos=z.infolist()
        names=[i.filename for i in infos]
        if len(names)>256 or len(names)!=len(set(names)) or sum(i.file_size for i in infos)>MAX_UNPACKED:
            raise ValueError("parent ZIP inventory/size")
        # Never extract arbitrary archive paths. Read only a frozen
        # allowlist of entries, writing to a private directory.
        allowed=["board_receipt.json","producer.json","capture.npz","run.status"]
        allowed += [f"group_{g:02d}.json" for g in range(11)]
        for name in allowed:
            k="r40/"+name
            if k not in names:
                if name.startswith("group_"): continue
                raise ValueError("required archive member missing: "+k)
            info=z.getinfo(k)
            cap=MAX_NPZ if name=="capture.npz" else 2*1024*1024
            if info.file_size>cap:
                raise ValueError("oversized member")
            (dest/name).write_bytes(z.read(k))
        s=z.getinfo("radius_summary.json")
        if s.file_size>2*1024*1024:
            raise ValueError("oversized summary")
        if json.loads(z.read(s))!=control["data"]:
            raise ValueError("logged parent summary mismatch")
    return dest

def check_arrays(cap,p):
    if cap.stat().st_size>MAX_NPZ or sha(cap)!=p["archive_sha256"]:
        raise ValueError("capture custody")
    expected={"x0":((97,512),"<f4"),"zh":((97,512),"<f4"),
              "left_operand":((97,512),"<f4"),"right_operand":((97,512),"<f4"),
              "logits":((81,9),"<f4"),
              **{n:((97,512),"<i8") for n in
                 ("input_lo","input_hi","wide_lo","wide_hi","image_lo","image_hi")}}
    with zipfile.ZipFile(cap) as z:
        infos=z.infolist()
        if len(infos)!=len(expected) or {i.filename for i in infos}!={n+".npy" for n in expected} or sum(i.file_size for i in infos)>MAX_NPZ:
            raise ValueError("capture archive inventory")
    with np.load(cap,allow_pickle=False) as a:
        for k,(shape,dtype) in expected.items():
            v=a[k]
            if v.shape!=shape or v.dtype.str!=dtype:
                raise ValueError("capture array shape/dtype")
            if dtype=="<f4" and not np.isfinite(v).all():
                raise ValueError("nonfinite capture")
            if dtype=="<i8" and (np.any(v<=-(1<<60)) or np.any(v>=(1<<60))):
                raise ValueError("capture integer magnitude")
        (lo,hi),meta=bridge_arrays(a["left_operand"],a["right_operand"],a["x0"],RADIUS)
        assert meta==p["bridge"]
        assert np.array_equal(lo,a["input_lo"]) and np.array_equal(hi,a["input_hi"])
        assert np.all(lo<=hi) and np.all(np.abs(lo)<(1<<50)) and np.all(np.abs(hi)<(1<<50))
        assert box_digest(lo,hi)==p["input_box_sha256"]
        assert box_digest(lo*64,hi*64)==p["wide_input_box_sha256"]
        wl,wu=a["wide_lo"],a["wide_hi"]
        il,iu=a["image_lo"],a["image_hi"]
        assert np.all(wl<=wu) and np.all(il<=iu)
        assert np.array_equal(il,wl//64) and np.array_equal(iu,-((-wu)//64))
        assert box_digest(wl,wu)==p["wide_output_box_sha256"]
        assert box_digest(il,iu)==p["output_box_sha256"]
        center=a["x0"].astype(np.float64)*(1<<30)
        assert np.all(np.abs(center)<(1<<50))
        assert box_digest(np.floor(center).astype(np.int64),np.ceil(center).astype(np.int64))==p["center_box_sha256"]
        assert (a["logits"].argmax(-1)+1).tolist()==p["native_digits"]

def parent_evidence(dest,control,entry):
    p=json.loads((dest/"producer.json").read_text())
    ps=sha(dest/"producer.json")
    d=json.loads((dest/"board_receipt.json").read_text())
    assert int((dest/"run.status").read_text())==0
    assert d["schema"]=="cert-dyn-30-full-board-v1" and d["status"]=="completed"
    assert d["radius_grid"]==RADIUS and d["root_index"]==control["root"]
    assert d["root_id"]==entry["id"] and d["roster_sha256"]==ROSTER_SHA
    assert p==d["producer"] and ps==d["producer_sha256"]
    assert p["roster_sha256"]==ROSTER_SHA and p["model"]["checkpoint_sha256"]==CHECKPOINT_SHA
    assert p["model"]["source_commit"]==SOURCE_COMMIT
    arm=next(x for x in control["data"]["arms"] if x["radius_grid"]==RADIUS)
    assert p["input_box_sha256"]==arm["input_box_sha256"]
    assert p["output_box_sha256"]==arm["output_box_sha256"]
    assert p["archive_sha256"]==arm["capture_sha256"] and p["bridge"]==arm["bridge"]
    assert d["producer_process"]==arm["producer_process"]
    assert d["producer_process"]["returncode"]==0 and d["producer_process"]["status"]=="completed"
    pn=d["producer_process"]["wall_ns"]
    check_arrays(dest/"capture.npz",p)
    attempts=d["group_attempts"]
    for item in attempts:
        f=dest/f'group_{item["group"]:02d}.json'
        if item["status"]=="completed":
            assert f.is_file() and json.loads(f.read_text())==item["receipt"]
    old=parent_audit(p,ps,pn,attempts,entry,RADIUS)
    for k in ("certified_cells","certified_indices","completed_groups","evaluated_cells",
              "certified_blank_cells","certified_given_cells","full_board_certified",
              "shared_total_wall_ns","max_admitted_path_ns","groups"):
        assert old[k]==d[k]
        assert old[k]==arm[k]
    assert old["certified_cells"]==control["certified_at_40"]
    targets=[i for i in range(81) if i not in old["certified_indices"]]
    assert targets==control["rescue_cells"]
    return p,ps,pn,old,targets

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
            rc=124;status="timeout"
    wall=time.monotonic_ns()-start
    if status=="completed" and wall>limit_ns:
        status="over_budget"
    return {"status":status,"returncode":rc,"wall_ns":wall}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--root",type=int,choices=range(6),required=True)
    ap.add_argument("--archive",type=Path,required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--audit-only",action="store_true")
    args=ap.parse_args()
    started=time.monotonic_ns()
    args.work=args.work.resolve()
    args.work.mkdir(parents=True,exist_ok=False)
    assert sha(ROSTER)==ROSTER_SHA
    entry=json.loads(ROSTER.read_text())["roots"][args.root]
    controls=json.loads((HERE/"parent_summaries.json").read_text())
    control=controls[args.root]
    assert control["root"]==args.root and control["source_commit"]==PARENT_COMMIT and control["run_id"]==PARENT_RUN
    dest=restore(args.archive,args.work,control)
    p,ps,pn,old,targets=parent_evidence(dest,control,entry)
    restore_ns=time.monotonic_ns()-started
    attempts=[]
    if args.audit_only:
        print(json.dumps({"schema":"cert-dyn-31-parent-audit-v1","root_id":entry["id"],
                          "certified_cells":old["certified_cells"],"targets":targets,
                          "zip_sha256":control["artifact_sha256"],"producer_sha256":ps,
                          "restore_and_audit_ns":restore_ns},sort_keys=True))
        return
    for cell in targets:
        receipt=args.work/f"cell_{cell:02d}.json"
        cmd=[sys.executable,str(HERE/"native_singleton.py"),str(args.checkpoint.resolve()),
             str(args.source_root.resolve()),"--root",str(args.root),"--work",str(dest),
             "--producer-sha",ps,"--cell",str(cell),"--receipt",str(receipt)]
        a=run_limited(cmd,CAP_NS-pn,args.work/f"cell_{cell:02d}.log")
        r=json.loads(receipt.read_text()) if receipt.is_file() else None
        if a["status"]=="completed":
            if not r or r.get("status") not in ("completed","overflow_rejected","model_identity_mismatch"):
                a["status"]="missing_receipt"
            else:
                a["status"]=r["status"]
        attempts.append({**a,"cell":cell,"path_ns":pn+a["wall_ns"],"receipt":r})
        atomic_json(args.work/"partial_attempts.json",attempts)
    # The actual immutable image and producer manifest must still match.
    assert sha(dest/"producer.json")==ps and sha(dest/"capture.npz")==p["archive_sha256"]
    outcome=audit(p,ps,pn,old,targets,attempts,entry)
    result={"schema":"cert-dyn-31-rescue-root-v1","root_id":entry["id"],"root_index":args.root,
        "radius_grid":RADIUS,"operand_radius":RADIUS/(1<<30),
        "parent_commit":PARENT_COMMIT,"parent_run_id":PARENT_RUN,
        "parent_artifact_id":control["artifact"],"parent_artifact_sha256":control["artifact_sha256"],
        "producer_sha256":ps,"archive_sha256":p["archive_sha256"],"input_box_sha256":p["input_box_sha256"],
        "output_box_sha256":p["output_box_sha256"],"bridge_sha256":p["bridge_sha256"],
        "prior_shared_worker_wall_ns":old["shared_total_wall_ns"],
        "prior_max_admitted_path_ns":old["max_admitted_path_ns"],
        "restore_and_audit_ns":restore_ns,"targets":targets,**outcome,
        "orchestration_wall_ns":time.monotonic_ns()-started}
    atomic_json(args.work/"rescue_receipt.json",{**result,"attempts":attempts})
    print(json.dumps(result,indent=2))
    if any(a["status"] in ("process_failed","missing_receipt") for a in attempts):
        raise SystemExit("one or more singleton processes failed; receipts retained")

if __name__=="__main__":
    main()
