"""CERT-DYN-21: preregistered synthetic-board confirmation of two-block certificates.

Only the board and frozen blank-cell roster change across roots. The
upstream and downstream checkers are imported from the parent tranches.
Every arm is a conditional ideal-real certificate, not a proof of the
model's correctness on the puzzle or its deployed FP32 trajectory.
"""
import argparse
import hashlib
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"cert_dyn_20"))
from native_polarized_link import (base,LinkGrid,WideGrid,PolarizedWideGrid,
    regrid,contains,box_digest,source_weights,GRID_BITS,TARGET_GRID,
    BudgetGrid,certify_final,self_test)
from verify_roster import validate_entry

# Each root has a point control, two original-method positive radii,
# and one matched polarized-method arm at the established frontier.
ARMS=[(36,0,"original"),(36,64,"original"),(36,96,"original"),
      (36,96,"polarized")]
ROSTER=Path(__file__).with_name("roster.json")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(24),required=True)
    ap.add_argument("--partial",type=Path)
    args=ap.parse_args()
    import torch
    base.torch=torch
    torch.set_num_threads(1);torch.set_num_interop_threads(1)
    root_index,variant=divmod(args.arm,len(ARMS))
    bits,r,method=ARMS[variant]
    roster_bytes=ROSTER.read_bytes()
    roster=json.loads(roster_bytes)
    assert roster["schema"]=="cert-dyn-21-roster-v1" and len(roster["roots"])==6
    entry=roster["roots"][root_index]
    validate_entry(entry)
    roster_hash=hashlib.sha256(roster_bytes).hexdigest()
    # Parent arithmetic self-tests see their original constants.
    self_test(bits)
    base.BOARD=entry["board"]
    base.CELLS=list(entry["cells"])
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody mismatch")
    sys.path.insert(0,str(args.source_root.resolve()))
    from torch.nn.attention import sdpa_kernel,SDPBackend
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM,encode_questions
    model=PureSudokuTRM.from_state_dict(torch.load(args.checkpoint,map_location="cpu",weights_only=True),
                                     dtype=torch.float32).eval()
    model.requires_grad_(False);model.h_cycles=1
    assert len(model.layers)==2 and model.l_cycles==6
    captured={};events=[];hooks=[]
    def pre(idx):
        def hook(_module,inputs):
            captured[(idx,"in")]=inputs[0].detach().clone()
            events.append((idx,"in"))
        return hook
    def post(idx):
        def hook(_module,inputs,output):
            captured[(idx,"out")]=output.detach().clone()
            events.append((idx,"out"))
        return hook
    for i,m in enumerate(model.layers):
        hooks.extend([m.register_forward_pre_hook(pre(i)),m.register_forward_hook(post(i))])
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        try:
            zh,zl=model.init_states(1)
            emb=model.encode_inputs(encode_questions([base.BOARD],"cpu"))
            zh,zl=model.act_step(zh,zl,emb)
        finally:
            for hook in hooks:
                hook.remove()
        assert events==[(i,phase) for _ in range(7) for i in range(2) for phase in ("in","out")]
        assert torch.equal(captured[(0,"out")],captured[(1,"in")])
        assert torch.equal(captured[(1,"out")],zh)
        x0=captured[(0,"in")][0]
        x1=captured[(1,"in")][0]
        selected=[model.puzzle_emb_len+i for i in base.CELLS]
        native_hidden=zh[0,selected]
        native_logits=model.digit_logits(zh)[0,base.CELLS]
        winners=native_logits.argmax(dim=-1).tolist()
    assert tuple(x0.shape)==tuple(x1.shape)==(97,512)
    g=PolarizedWideGrid(bits) if method=="polarized" else WideGrid(bits)
    coarse=LinkGrid(GRID_BITS);S=coarse.S
    begin=time.monotonic()
    common_box=coarse.ingress(x0,r)
    box=regrid(common_box,GRID_BITS,bits)
    assert contains(regrid(box,bits,GRID_BITS),common_box) and contains(common_box,regrid(box,bits,GRID_BITS))
    target=coarse.ingress(x1,TARGET_GRID)
    rec={"schema":"cert-dyn-21-native-v1","checkpoint_sha256":base.SHA,"source_commit":base.SOURCE,
         "board":base.BOARD,"arm":args.arm,"root_index":root_index,
         "root_id":entry["id"],"roster_sha256":roster_hash,"clues":entry["clues"],
         "cells":base.CELLS,"native_digits":[w+1 for w in winners],
         "solution_digits":[int(entry["solution"][i]) for i in base.CELLS],
         "native_correct_labels":sum(w+1==int(entry["solution"][i]) for w,i in zip(winners,base.CELLS,strict=True)),
         "variant":variant,"upstream_method":method,"grid_bits":GRID_BITS,"upstream_grid_bits":bits,"upstream_radius_grid":r,
         "upstream_radius":r/S,"target_radius_grid":TARGET_GRID,"input_dimension":x0.numel(),
         "input_box_sha256":box_digest(common_box),"wide_input_box_sha256":box_digest(box),"target_box_sha256":box_digest(target),
         "source_two_block_link_exact_fp32":True,"source_h_cycle_capture_count":len(events),
         "scope":"ideal-real two-block final H-update composition from identical common-grid input box, matched upstream gated-product enclosure and unchanged centered/extra quadratic final readout; new deterministic synthetic board, no training-set disjointness, earlier L/H trajectory, deployed FP32 rounding or puzzle correctness claim",
         "stages":{},"linked_labels":0,"status":"started"}
    def save():
        rec["seconds"]=time.monotonic()-begin
        rec["peak_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if args.partial:
            temp=args.partial.with_suffix(".tmp")
            temp.write_text(json.dumps(rec,indent=2)+"\n")
            temp.replace(args.partial)
    save()
    try:
        W={k:g.ingress(v) for k,v in source_weights(model.layers[0]).items()}
        cos=g.ingress(model.cos.unsqueeze(0));sin=g.ingress(model.sin.unsqueeze(0))
        t=time.monotonic()
        wide_upstream,details=g.forward_all(box,W,cos,sin)
        upstream=regrid(wide_upstream,bits,GRID_BITS)
        assert contains(regrid(upstream,GRID_BITS,bits),wide_upstream)
        # Diagnostic radius needed to contain the entire propagated box.
        # Ingress center endpoints account for exact outward grid rounding.
        center=coarse.ingress(x1,0)
        required=max(0,int((center[0]-upstream[0]).max()),int((upstream[1]-center[1]).max()))
        link=contains(target,upstream)
        rec["stages"]["upstream"]={"status":"completed","seconds":time.monotonic()-t,
            "all_coordinates":upstream[0].numel(),"output_box_sha256":box_digest(upstream),
            "wide_output_box_sha256":box_digest(wide_upstream),
            "wide_output_width":g.width(wide_upstream),"regridded_output_width":coarse.width(upstream),
            "native_center_enclosed":coarse.contains_float(upstream,x1),"wide_native_center_enclosed":g.contains_float(wide_upstream,x1),
            "target_contains_upstream":link,
            "required_target_radius_grid":required,"required_target_radius":required/S,
            "details":details}
        rec["status"]="upstream_completed";save()
    except OverflowError as e:
        rec["stages"]["upstream"]={"status":"overflow_rejected","reason":str(e)}
        rec["status"]="completed";save()
        print(json.dumps(rec,indent=2));return
    # Each capped arm computes just one upstream variant and the same
    # complete DYN-19 downstream BudgetGrid. Compare across matched arms.
    rec["stages"]["fixed_target"]={"status":"containment_only","admitted":link}
    save()
    good=set()
    for label,grid in (("centered_budget",BudgetGrid(GRID_BITS)),):
        try:
            result=certify_final(upstream,model,selected,winners,native_hidden,native_logits,grid)
            assert result["input_box_sha256"]==rec["stages"]["upstream"]["output_box_sha256"]
            result["certified_correct_labels"]=sum(row["certified"] and row["digit"]==int(entry["solution"][row["cell"]]) for row in result["rows"])
            rec["stages"][label]=result
            good.update(row["cell"] for row in result["rows"] if row["certified"])
            rec["linked_labels"]=len(good)
        except OverflowError as exc:
            rec["stages"][label]={"status":"overflow_rejected","reason":str(exc)}
        save()
    rec["status"]="completed";save()
    print(json.dumps(rec,indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
