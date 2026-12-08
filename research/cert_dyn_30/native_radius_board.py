"""Restricted binary32 rounded injection and shared full-board readout.

Producer and consumers are trusted numerical checkers under the inherited
ideal-real and integer backend contracts. Digests bind their receipts;
they are not cryptographic proofs of the numerical computation.
"""
import argparse
import hashlib
import json
import os
import platform
import resource
import sys
import time
import zipfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
for name in ("cert_dyn_19","cert_dyn_21","cert_dyn_26","cert_dyn_27","cert_dyn_28"):
    sys.path.insert(0,str(ROOT/name))
from native_centered_link import (base,LinkGrid,WideGrid,regrid,assert_box,
    contains,box_digest,source_weights,BudgetGrid,certify_final,self_test)
from verify_roster import validate_entry
from board_ledger import groups
from radius_lattice import bridge,RADII

def bridge_digest(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(",",":")).encode()).hexdigest()

ROSTER=ROOT/"cert_dyn_21"/"roster.json"
ROSTER_SHA="e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159"
VISIT=12
GRID=30
WIDE=36
MAX_ARCHIVE=4*1024*1024
ARRAYS={"x0":((97,512),"<f4"),"zh":((97,512),"<f4"),
        "left_operand":((97,512),"<f4"),"right_operand":((97,512),"<f4"),
        "logits":((81,9),"<f4"),
        **{name:((97,512),"<i8") for name in
           ("input_lo","input_hi","wide_lo","wide_hi","image_lo","image_hi")}}

def atomic_json(path,data):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    os.replace(tmp,path)

def sha(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for data in iter(lambda:f.read(1<<20),b""):
            h.update(data)
    return h.hexdigest()

def root_entry(index):
    if sha(ROSTER)!=ROSTER_SHA:
        raise ValueError("roster custody")
    entry=json.loads(ROSTER.read_text())["roots"][index]
    validate_entry(entry)
    return entry

def init_model(args):
    import torch
    base.torch=torch
    torch.set_num_threads(1);torch.set_num_interop_threads(1)
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody")
    sys.path.insert(0,str(args.source_root.resolve()))
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM,encode_questions
    model=PureSudokuTRM.from_state_dict(torch.load(args.checkpoint,map_location="cpu",weights_only=True),
                                     dtype=torch.float32).eval()
    model.requires_grad_(False);model.h_cycles=1
    assert len(model.layers)==2 and model.l_cycles==6 and model.puzzle_emb_len==16
    return torch,model,encode_questions

def model_identity(args,model):
    # Bind actual decoded matrices and runtime-created stored RoPE.
    h=hashlib.sha256()
    for i,layer in enumerate(model.layers):
        weights=source_weights(layer,model.lm_head if i==1 else None)
        for k,v in sorted(weights.items()):
            a=v.detach().cpu().contiguous().numpy().astype("<f4",copy=False)
            h.update(json.dumps([i,k,list(a.shape)],separators=(",",":")).encode())
            h.update(a.tobytes())
    for k in ("cos","sin"):
        a=getattr(model,k).detach().cpu().contiguous().numpy().astype("<f4",copy=False)
        h.update(json.dumps([k,list(a.shape)],separators=(",",":")).encode())
        h.update(a.tobytes())
    source=args.source_root/"mechinterp/loopscope02/scripts"
    return {"checkpoint_sha256":base.SHA,"source_commit":base.SOURCE,
            "decoded_model_sha256":h.hexdigest(),
            "source_files_sha256":{k:sha(source/k) for k in ("trm_sudoku.py","sudoku_prop.py")}}

def backend(torch):
    p=Path("/proc/cpuinfo")
    cpu=next((line.split(":",1)[1].strip() for line in p.read_text().splitlines()
              if line.startswith("model name") and ":" in line),"unknown") if p.exists() else "unknown"
    return {"torch_version":str(torch.__version__),"platform":platform.machine(),
            "cpu_model":cpu,"threads":torch.get_num_threads()}

def capture(torch,model,encode,entry):
    from torch.nn.attention import sdpa_kernel,SDPBackend
    found={};events=[];hooks=[]
    original=model.run_l_level
    operands={};call_count=0
    def record_call(state,injection):
        nonlocal call_count
        call_count+=1
        operands['h']=state.detach().clone()
        operands['l']=injection.detach().clone()
        return original(state,injection)
    def pre(i):
        def hook(_m,inputs):
            found[(i,"in")]=inputs[0].detach().clone()
            events.append((i,"in"))
        return hook
    def post(i):
        def hook(_m,inputs,output):
            found[(i,"out")]=output.detach().clone()
            events.append((i,"out"))
        return hook
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        zh,zl=model.init_states(1)
        emb=model.encode_inputs(encode([entry["board"]],"cpu"))
        for visit in range(1,VISIT+1):
            if visit==VISIT:
                previous_h=zh.detach().clone()
                model.run_l_level=record_call
                for i,m in enumerate(model.layers):
                    hooks.extend([m.register_forward_pre_hook(pre(i)),m.register_forward_hook(post(i))])
            try:
                zh,zl=model.act_step(zh,zl,emb)
            finally:
                for hook in hooks:
                    hook.remove()
                hooks.clear()
                if visit==VISIT:
                    model.run_l_level=original
            assert bool(torch.isfinite(zh).all() and torch.isfinite(zl).all())
        assert events==[(i,phase) for _ in range(7) for i in range(2) for phase in ("in","out")]
        assert torch.equal(found[(0,"out")],found[(1,"in")])
        assert torch.equal(found[(1,"out")],zh)
        x0=found[(0,"in")][0];x1=found[(1,"in")][0]
        logits=model.digit_logits(zh)[0]
        assert call_count==7
        assert torch.equal(operands["h"],previous_h) and torch.equal(operands["l"],zl)
        assert torch.equal((operands["h"]+operands["l"])[0],x0)
    assert tuple(x0.shape)==tuple(x1.shape)==tuple(zh[0].shape)==(97,512)
    assert tuple(logits.shape)==(81,9)
    return x0,x1,zh[0],logits,len(events),operands['h'][0],operands['l'][0],call_count

def save_archive(path,values):
    import numpy as np
    if set(values)!=set(ARRAYS):
        raise ValueError("array inventory")
    arrays={}
    for name,(shape,dtype) in ARRAYS.items():
        a=values[name].detach().cpu().contiguous().numpy().astype(dtype,copy=False)
        if a.shape!=shape or a.dtype.str!=dtype:
            raise ValueError("archive shape/dtype")
        arrays[name]=a
    tmp=path.with_suffix(".tmp")
    with tmp.open("wb") as f:
        np.savez(f,**arrays)
    if tmp.stat().st_size>MAX_ARCHIVE:
        raise ValueError("archive size")
    os.replace(tmp,path)
    return sha(path)

def load_archive(path,expected_sha):
    import numpy as np
    torch=base.torch
    if not path.is_file() or path.stat().st_size>MAX_ARCHIVE or sha(path)!=expected_sha:
        raise ValueError("archive custody")
    with zipfile.ZipFile(path) as z:
        infos=z.infolist()
        if len(infos)!=len(ARRAYS) or {x.filename for x in infos}!={k+".npy" for k in ARRAYS}:
            raise ValueError("archive inventory")
        if sum(x.file_size for x in infos)>MAX_ARCHIVE:
            raise ValueError("uncompressed archive size")
    result={}
    with np.load(path,allow_pickle=False) as archive:
        for k,(shape,dtype) in ARRAYS.items():
            a=archive[k]
            if a.shape!=shape or a.dtype.str!=dtype:
                raise ValueError("array shape/dtype")
            if dtype=="<f4" and not np.isfinite(a).all():
                raise ValueError("nonfinite capture")
            result[k]=torch.from_numpy(a.copy())
    return result

def produce(args,entry):
    start=time.monotonic()
    torch,model,encode=init_model(args)
    # Parent integration regression, including the final checker.
    self_test(WIDE)
    base.BOARD=entry["board"]
    x0,x1,zh,logits,events,left,right,call_count=capture(torch,model,encode,entry)
    identity=model_identity(args,model)
    coarse=LinkGrid(GRID);wide=WideGrid(WIDE)
    region,bridge_meta=bridge(left,right,x0,args.radius)
    lifted=regrid(region,GRID,WIDE)
    assert contains(regrid(lifted,WIDE,GRID),region) and contains(region,regrid(lifted,WIDE,GRID))
    native_digits=(logits.argmax(-1)+1).tolist()
    rec={"schema":"cert-dyn-30-producer-v1","root_id":entry["id"],"root_index":args.root,
        "roster_sha256":ROSTER_SHA,"target_visit":VISIT,"radius_grid":args.radius,"region_kind":"rn_even_fp32_operands",
        "grid_bits":GRID,"wide_bits":WIDE,"input_dimension":49664,
        "board":entry["board"],"solution_digits":[int(d) for d in entry["solution"]],
        "native_digits":native_digits,"native_solution_agreement":sum(str(d)==s for d,s in zip(native_digits,entry["solution"],strict=True)),
        "source_h_cycle_capture_count":events,"source_two_block_link_exact_fp32":True,
        "h_injection_call_count":call_count,"bridge":bridge_meta,
        "bridge_sha256":bridge_digest(bridge_meta),
        "center_box_sha256":box_digest(coarse.ingress(x0,0)),"input_box_sha256":box_digest(region),
        "wide_input_box_sha256":box_digest(lifted),"model":identity,"backend":backend(torch),
        "status":"capture_completed"}
    def save():
        rec["seconds"]=time.monotonic()-start
        rec["peak_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        atomic_json(args.work/"producer.json",rec)
    save()
    try:
        W={k:wide.ingress(v) for k,v in source_weights(model.layers[0]).items()}
        cos=wide.ingress(model.cos.unsqueeze(0));sin=wide.ingress(model.sin.unsqueeze(0))
        t=time.monotonic()
        image36,detail=wide.forward_all(lifted,W,cos,sin)
        image30=regrid(image36,WIDE,GRID)
        assert contains(regrid(image30,GRID,WIDE),image36)
        rec.update(upstream_seconds=time.monotonic()-t,
            wide_output_box_sha256=box_digest(image36),output_box_sha256=box_digest(image30),
            output_width=coarse.width(image30),query_count=detail["query_count"],
            chunks=detail["chunks"],native_intermediate_enclosed=coarse.contains_float(image30,x1))
        assert rec["query_count"]==97
        archive=args.work/"capture.npz"
        rec["archive_sha256"]=save_archive(archive,{"x0":x0,"zh":zh,"logits":logits,
            "left_operand":left,"right_operand":right,
            "input_lo":region[0],"input_hi":region[1],"wide_lo":image36[0],"wide_hi":image36[1],
            "image_lo":image30[0],"image_hi":image30[1]})
        rec["archive_size_bytes"]=archive.stat().st_size
        rec["status"]="completed"
    except OverflowError as exc:
        rec.update(status="overflow_rejected",reason=str(exc))
    save()

def consume(args,entry):
    start=time.monotonic()
    torch,model,_=init_model(args)
    path=args.work/"producer.json"
    p=json.loads(path.read_text())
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
        raise ValueError("model/RoPE/source custody")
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
    cells=groups()[args.group]
    base.BOARD=entry["board"];base.CELLS=cells
    selected=[model.puzzle_emb_len+i for i in cells]
    winners=[int(entry["solution"][i])-1 for i in cells]
    rec={"schema":"cert-dyn-30-readout-v1","root_id":entry["id"],"group":args.group,
         "cells":cells,"producer_sha256":sha(path),"archive_sha256":p["archive_sha256"],
         "input_box_sha256":p["input_box_sha256"],"output_box_sha256":p["output_box_sha256"],
         "model":identity,"bridge_sha256":p["bridge_sha256"],"status":"started"}
    def save():
        rec["seconds"]=time.monotonic()-start
        rec["peak_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        atomic_json(args.work/f"group_{args.group:02d}.json",rec)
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
    ap.add_argument("mode",choices=("produce","consume"))
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--root",type=int,choices=range(6),required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--radius",type=int,choices=RADII,required=True)
    ap.add_argument("--group",type=int,choices=range(11))
    args=ap.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    entry=root_entry(args.root)
    if args.mode=="produce":
        if args.group is not None:
            raise ValueError("producer group")
        produce(args,entry)
    else:
        if args.group is None:
            raise ValueError("consumer group")
        consume(args,entry)

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
