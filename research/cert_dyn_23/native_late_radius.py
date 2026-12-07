"""CERT-DYN-23: smaller H12 radii and FP64 directional diagnostics.

The H/L state is carried through repeated native h_cycles=1 calls.
The certificate starts only at the captured input of the target H update's
two-block stack. The earlier trajectory supplies the center, not a proof.
"""
import argparse
import hashlib
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_dyn_20","cert_dyn_21"):
    sys.path.insert(0,str(root/name))
from native_polarized_link import (base,LinkGrid,WideGrid,regrid,contains,
    box_digest,source_weights,GRID_BITS,TARGET_GRID,BudgetGrid,certify_final,self_test)
from verify_roster import validate_entry
from directional_probe import probe

ROSTER=root/"cert_dyn_21"/"roster.json"
ROSTER_SHA="e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159"
# Fixed H12 arms: point-gradient/finite-corner diagnostics, and four
# smaller positive radii on the common 30-bit input grid.
ARMS=[(12,0,"probe"),(12,1,"certificate"),(12,4,"certificate"),
      (12,8,"certificate"),(12,16,"certificate")]

def diagnostic(model,zh,entry,visit,elapsed):
    logits=model.digit_logits(zh)[0]
    top=logits.topk(2,dim=-1)
    digits=logits.argmax(-1).tolist()
    pred="".join(str(x+1) for x in digits)
    assert len(pred)==81
    board,solution,cells=entry["board"],entry["solution"],entry["cells"]
    blanks=[i for i,c in enumerate(board) if c=="."]
    givens=[i for i,c in enumerate(board) if c!="."]
    margins=(top.values[:,0]-top.values[:,1]).tolist()
    return {"visit":visit,"trajectory_seconds":elapsed,"prediction":pred,
        "selected_digits":[int(pred[i]) for i in cells],
        "selected_correct":sum(pred[i]==solution[i] for i in cells),
        "blank_correct":sum(pred[i]==solution[i] for i in blanks),
        "blank_count":len(blanks),"given_correct":sum(pred[i]==board[i] for i in givens),
        "given_count":len(givens),"all_correct":sum(a==b for a,b in zip(pred,solution,strict=True)),
        "solved":pred==solution,"distinct_selected_digits":len({pred[i] for i in cells}),
        "selected_min_fp32_margin":min(margins[i] for i in cells),
        "selected_ties":sum(margins[i]==0 for i in cells)}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(30),required=True)
    ap.add_argument("--partial",type=Path)
    args=ap.parse_args()
    begin=time.monotonic()
    import torch
    base.torch=torch
    torch.set_num_threads(1);torch.set_num_interop_threads(1)
    root_index,variant=divmod(args.arm,len(ARMS))
    visit_target,r,kind=ARMS[variant]
    bits=36;method="original"
    raw=ROSTER.read_bytes();roster_hash=hashlib.sha256(raw).hexdigest()
    assert roster_hash==ROSTER_SHA
    entry=json.loads(raw)["roots"][root_index]
    validate_entry(entry)
    if kind=="certificate":
        self_test(bits)
    base.BOARD=entry["board"];base.CELLS=list(entry["cells"])
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody mismatch")
    rec={"schema":"cert-dyn-23-native-v1","checkpoint_sha256":base.SHA,
         "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,
         "root_index":root_index,"root_id":entry["id"],"roster_sha256":roster_hash,
         "clues":entry["clues"],"cells":base.CELLS,
         "solution_digits":[int(entry["solution"][i]) for i in base.CELLS],
         "variant":variant,"kind":kind,"target_visit":visit_target,
         "upstream_method":method,"grid_bits":GRID_BITS,"upstream_grid_bits":bits,
         "upstream_radius_grid":r,"upstream_radius":r/(1<<GRID_BITS),
         "target_radius_grid":TARGET_GRID,"trajectory":[],"stages":{},
         "linked_labels":0,"status":"started",
         "scope":"native H12 trajectory; uncertified FP64 directional probes or local ideal-real two-block certificates at smaller positive radii; no earlier recurrence, deployed rounding, training-disjointness or task-correctness proof"}
    def save():
        rec["seconds"]=time.monotonic()-begin
        rec["peak_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if args.partial:
            temp=args.partial.with_suffix(".tmp")
            temp.write_text(json.dumps(rec,indent=2)+"\n")
            temp.replace(args.partial)
    save()
    sys.path.insert(0,str(args.source_root.resolve()))
    from torch.nn.attention import sdpa_kernel,SDPBackend
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM,encode_questions
    model=PureSudokuTRM.from_state_dict(torch.load(args.checkpoint,map_location="cpu",weights_only=True),
                                     dtype=torch.float32).eval()
    model.requires_grad_(False)
    original_cycles=model.h_cycles
    model.h_cycles=1
    assert len(model.layers)==2 and model.l_cycles==6
    rec["checkpoint_model_h_cycles"]=original_cycles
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
    trajectory_start=time.monotonic()
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        zh,zl=model.init_states(1)
        initial=(zh.clone(),zl.clone())
        emb=model.encode_inputs(encode_questions([base.BOARD],"cpu"))
        for visit in range(1,visit_target+1):
            if visit==visit_target:
                for i,m in enumerate(model.layers):
                    hooks.extend([m.register_forward_pre_hook(pre(i)),m.register_forward_hook(post(i))])
            try:
                zh,zl=model.act_step(zh,zl,emb)
            finally:
                for hook in hooks:
                    hook.remove()
                hooks.clear()
            assert bool(torch.isfinite(zh).all() and torch.isfinite(zl).all())
            row=diagnostic(model,zh,entry,visit,time.monotonic()-trajectory_start)
            rec["trajectory"].append(row)
            rec["status"]="trajectory_running"
            if kind=="diagnostic" and visit==3:
                # Verify exact native grouping parity for three H cycles
                # with identical initial states and no ACT halting/reset.
                model.h_cycles=3
                try:
                    gzh,gzl=model.act_step(initial[0].clone(),initial[1].clone(),emb)
                finally:
                    model.h_cycles=1
                rec["three_cycle_grouping_parity"]=bool(torch.equal(zh,gzh) and torch.equal(zl,gzl))
                assert rec["three_cycle_grouping_parity"]
            save()
        rec["native_trajectory_seconds"]=time.monotonic()-trajectory_start
        last=rec["trajectory"][-1]
        rec["native_digits"]=last["selected_digits"]
        rec["native_correct_labels"]=last["selected_correct"]
        rec["native_blank_correct"]=last["blank_correct"]
        rec["native_blank_count"]=last["blank_count"]
        rec["native_solved"]=last["solved"]
        rec["status"]="trajectory_completed";save()
        assert events==[(i,phase) for _ in range(7) for i in range(2) for phase in ("in","out")]
        assert torch.equal(captured[(0,"out")],captured[(1,"in")])
        assert torch.equal(captured[(1,"out")],zh)
        x0=captured[(0,"in")][0];x1=captured[(1,"in")][0]
        selected=[model.puzzle_emb_len+i for i in base.CELLS]
        native_hidden=zh[0,selected]
        native_logits=model.digit_logits(zh)[0,base.CELLS]
        winners=native_logits.argmax(dim=-1).tolist()
        assert [w+1 for w in winners]==rec["native_digits"]
    assert tuple(x0.shape)==tuple(x1.shape)==(97,512)
    rec.update(input_dimension=x0.numel(),source_two_block_link_exact_fp32=True,
        source_h_cycle_capture_count=len(events),
        center_box_sha256=box_digest(LinkGrid(GRID_BITS).ingress(x0,0)))
    save()
    if kind=="probe":
        with torch.enable_grad():
            rec["fp64_probe"]=probe(model,x0,selected,winners,native_logits,entry["seed"])
        rec["status"]="completed";save()
        print(json.dumps(rec,indent=2));return
    g=WideGrid(bits)
    coarse=LinkGrid(GRID_BITS);S=coarse.S
    common_box=coarse.ingress(x0,r)
    box=regrid(common_box,GRID_BITS,bits)
    assert contains(regrid(box,bits,GRID_BITS),common_box) and contains(common_box,regrid(box,bits,GRID_BITS))
    target=coarse.ingress(x1,TARGET_GRID)
    rec.update(input_dimension=x0.numel(),input_box_sha256=box_digest(common_box),
        wide_input_box_sha256=box_digest(box),target_box_sha256=box_digest(target),
        source_two_block_link_exact_fp32=True,source_h_cycle_capture_count=len(events),
        status="certificate_started")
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
