"""CERT-DYN-24: regional interval adjoints at the frozen H12 capture.

The H/L state is carried through repeated native h_cycles=1 calls.
The certificate starts only at the captured input of the target H update's
two-block stack. The earlier trajectory supplies the center, not a proof.
"""
import argparse
import hashlib
import json
import platform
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
from interval_adjoint import certify,self_test as adjoint_self_test

ROSTER=root/"cert_dyn_21"/"roster.json"
ROSTER_SHA="e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159"
# Fixed first blank cell, all eight competitor objectives.
# Known positive-radius control and two previously failed radii.
ARMS=[(12,16,"certificate"),(12,64,"certificate"),(12,96,"certificate")]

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
    ap.add_argument("--arm",type=int,choices=range(18),required=True)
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
    adjoint_self_test()
    base.BOARD=entry["board"];base.CELLS=list(entry["cells"])
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody mismatch")
    rec={"schema":"cert-dyn-24-native-v1","checkpoint_sha256":base.SHA,
         "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,
         "root_index":root_index,"root_id":entry["id"],"roster_sha256":roster_hash,
         "clues":entry["clues"],"cells":base.CELLS,
         "solution_digits":[int(entry["solution"][i]) for i in base.CELLS],
         "variant":variant,"kind":kind,"target_visit":visit_target,
         "upstream_method":method,"grid_bits":GRID_BITS,"upstream_grid_bits":bits,
         "upstream_radius_grid":r,"upstream_radius":r/(1<<GRID_BITS),
         "target_radius_grid":TARGET_GRID,"trajectory":[],"stages":{},
         "linked_labels":0,"status":"started",
         "scope":"native H12 trajectory; local ideal-real interval adjoint certificate of first frozen blank cell for the two-block stack; no earlier recurrence, deployed rounding, training-disjointness or task-correctness proof"}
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
    cpu_info=Path("/proc/cpuinfo")
    cpu_model=next((line.split(":",1)[1].strip() for line in cpu_info.read_text().splitlines()
                    if line.startswith("model name") and ":" in line),"unknown") if cpu_info.exists() else "unknown"
    rec["capture_backend"]={"torch_version":str(torch.__version__),"platform":platform.machine(),
                            "cpu_model":cpu_model,"threads":torch.get_num_threads()}
    rec.update(input_dimension=x0.numel(),source_two_block_link_exact_fp32=True,
        source_h_cycle_capture_count=len(events),
        center_box_sha256=box_digest(LinkGrid(GRID_BITS).ingress(x0,0)))
    save()
    region=LinkGrid(GRID_BITS).ingress(x0,r)
    rec.update(input_box_sha256=box_digest(region),target_cell=base.CELLS[0],
               target_digit=winners[0]+1,status="adjoint_started")
    save()
    def checkpoint(info,rows):
        rec["stages"]["interval_adjoint"]={"status":"running",**info,
            "objectives":list(rows),"completed_objectives":len(rows)}
        save()
    try:
        result=certify(model,x0,[selected[0]],winners[0],region,checkpoint)
        rec["stages"]["interval_adjoint"]={"status":"completed",**result,
            "completed_objectives":len(result["objectives"])}
        rec["linked_labels"]=int(result["label_certified"])
        rec["certified_correct_labels"]=int(result["label_certified"] and
                                           winners[0]+1==int(entry["solution"][base.CELLS[0]]))
    except OverflowError as exc:
        rec["stages"]["interval_adjoint"]={**rec["stages"].get("interval_adjoint",{}),
                                          "status":"overflow_rejected","reason":str(exc)}
        rec["certified_correct_labels"]=0
    rec["status"]="completed";save()
    print(json.dumps(rec,indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
