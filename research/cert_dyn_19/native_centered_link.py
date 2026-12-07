"""CERT-DYN-19: shared upstream image, centered final readout and bounded
additional quadratic refinements. All numerical claims use ideal-real
operator semantics and are conditional on the same two-block input box.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_dyn_17","cert_dyn_18","cert_dyn_16"):
    sys.path.insert(0,str(root/name))
from native_wide_link import (base,LinkGrid,WideGrid,regrid,assert_box,contains,
    box_digest,source_weights,GRID_BITS,TARGET_GRID,self_test as wide_self_test)
from native_two_block_link import RatioGrid,paired_margins
from native_interval_block import part
from native_centered_attention import CenteredGrid,self_test as centered_self_test

# 30-bit matched regression; then the 36-bit precision experiment around
# the known 2^-24 frontier. Radii in common 30-bit grid units.
ARMS=[(30,64),(36,0),(36,64),(36,96),(36,128),(36,160),(36,192),(36,256)]
EXTRA_QUADRATIC_BUDGET=6

def select_targets(lower,excluded,budget):
    T,O=lower.shape
    ordered=sorted((int(lower[t,j]),t,j) for t in range(T)
                   for j in range(O) if int(lower[t,j])<=0 and (t,j) not in excluded)
    first=[];rest=[];seen=set()
    for item in ordered:
        if item[1] in seen:
            rest.append(item)
        else:
            first.append(item)
            seen.add(item[1])
    return (first+rest)[:budget]

class BudgetGrid(CenteredGrid):
    def transported_margins(self):
        centered,width=super().transported_margins()
        self.centered_min=list(centered)
        lower=self.centered_parts[3][0].clone()
        q=self.quadratic_stats
        excluded=set()
        if q.get("status")=="completed":
            t,j=q["token_index"],q["competitor_index"]
            excluded.add((t,j))
            lower[t,j]=q["new_surrogate_lower_grid"]
        for row in self.centered_stats.get("refinements",[]):
            if row["status"]=="completed":
                t,j=row["token_index"],row["competitor_index"]
                assert int(lower[t,j])==row["old_scaled_lower_grid"]
                lower[t,j]=row["new_scaled_lower_grid"]
        assert [int(row.min()) for row in lower]==centered
        targets=select_targets(lower,excluded,EXTRA_QUADRATIC_BUDGET)
        self.extra_quadratic_stats={"budget":EXTRA_QUADRATIC_BUDGET,"targets":len(targets),
            "objectives_recovered":0,"refinements":[],"seconds":0.0}
        if not targets:
            return centered,width
        start=time.monotonic()
        G,U,dh,C,fp,curv,ub,da,db=self.quadratic_parts
        for old,t,j in targets:
            assert (t,j) not in excluded
            assert int(lower[t,j])==old
            row={"token_index":t,"competitor_index":j,"old_scaled_lower_grid":old}
            ts=time.monotonic()
            try:
                r=self._absolute(dh)[t]
                c=part(C,(t,j,slice(None)))
                beta=self.mul(c,part(fp,t))
                gamma=self.mul(self.mul(c,self.divide_int(part(curv,t),2)),part(ub,t))
                qlo,stats=self.joint_quadratic_lower(G,U,r,beta,gamma,da[t],db[t])
                previous=int(self.signed_rem[0][t,j])
                improved=max(previous,qlo)
                if improved>int(self.signed_rem[1][t,j]):
                    raise ArithmeticError("quadratic lower exceeds old upper")
                delta=improved-previous
                sigma=self.minimum_sigma_grid(self.pre_rms_attention,t)
                increment=delta*sigma//self.S
                updated=old+increment
                if abs(updated)>=base.LIMIT:
                    raise OverflowError("budget surrogate increment")
                lower[t,j]=updated
                excluded.add((t,j))
                row.update(stats,status="completed",old_remainder_lower_grid=previous,
                    new_remainder_lower_grid=improved,remainder_improvement_grid=delta,
                    sigma_lower_grid=sigma,scaled_increment_grid=increment,
                    new_scaled_lower_grid=updated,recovered=(old<=0<updated))
                self.extra_quadratic_stats["objectives_recovered"]+=int(old<=0<updated)
            except OverflowError as exc:
                row.update(status="overflow_fallback",reason=str(exc))
            row["seconds"]=time.monotonic()-ts
            self.extra_quadratic_stats["refinements"].append(row)
        self.extra_quadratic_stats["seconds"]=time.monotonic()-start
        result=[int(row.min()) for row in lower]
        assert all(x>=y for x,y in zip(result,centered,strict=True))
        return result,width

def self_test(bits):
    wide_self_test(bits)
    centered_self_test()
    torch=base.torch
    lower=torch.tensor([[-8,-7,1],[-3,1,1],[-4,-2,1]],dtype=torch.int64)
    assert select_targets(lower,{(0,0)},3)==[(-7,0,1),(-4,2,0),(-3,1,0)]
    assert select_targets(lower,{(0,0)},0)==[]
    assert select_targets(torch.ones((3,3),dtype=torch.int64),set(),6)==[]

def certify_final(box,model,selected,winners,native_hidden,native_logits,grid):
    """Replay the same sufficient tests on the same box with chosen grid."""
    W={k:grid.ingress(v) for k,v in source_weights(model.layers[1],model.lm_head).items()}
    cos=grid.ingress(model.cos.unsqueeze(0));sin=grid.ingress(model.sin.unsqueeze(0))
    captured=[]
    original=grid.rms
    def capture(a):
        captured.append(a)
        return original(a)
    grid.rms=capture
    start=time.monotonic()
    z,logits,widths=grid.block(box,W,cos,sin,selected)
    assert len(captured)==2
    paired=paired_margins(grid,z,W["head"],winners)
    pre=paired_margins(grid,captured[-1],W["head"],winners)
    fused,_=grid.fused_margins(W["head"],W["down"],winners)
    tay,_=grid.taylor_margins(W["head"],W["down"],W["gate_up"],winners)
    trans,_=grid.transported_margins()
    rows=[]
    for i,w in enumerate(winners):
        separate=int(logits[0][i,w])-max(int(logits[1][i,j]) for j in range(9) if j!=w)
        margins=[separate,paired[i],pre[i],fused[i],tay[i],trans[i]]
        centered=getattr(grid,"centered_min",trans)[i]
        centered_ok=any(m>0 for m in [separate,paired[i],pre[i],fused[i],tay[i],centered])
        rows.append({"cell":base.CELLS[i],"digit":w+1,"certified":any(m>0 for m in margins),
                     "centered_certified":centered_ok,"centered_scaled_surrogate_grid":centered,
                     "separate_grid":separate,"paired_grid":paired[i],"pre_rms_grid":pre[i],
                     "fused_grid":fused[i],"taylor_grid":tay[i],"scaled_surrogate_grid":trans[i]})
    return {"status":"completed","input_box_sha256":box_digest(box),
            "certified_labels":sum(r["certified"] for r in rows),
            "centered_certified_labels":sum(r["centered_certified"] for r in rows),"rows":rows,
            "native_hidden_enclosed":grid.contains_float(z,native_hidden),
            "native_logits_enclosed":grid.contains_float(logits,native_logits),
            "widths":widths,"quadratic_stats":grid.quadratic_stats,
            "ratio_stats":grid.ratio_stats,"centered_stats":getattr(grid,"centered_stats",None),
            "extra_quadratic_stats":getattr(grid,"extra_quadratic_stats",None),"seconds":time.monotonic()-start}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(len(ARMS)),required=True)
    ap.add_argument("--partial",type=Path)
    args=ap.parse_args()
    import torch
    base.torch=torch
    torch.set_num_threads(1);torch.set_num_interop_threads(1)
    bits,r=ARMS[args.arm]
    self_test(bits)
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
    g=WideGrid(bits);coarse=LinkGrid(GRID_BITS);S=coarse.S
    begin=time.monotonic()
    common_box=coarse.ingress(x0,r)
    box=regrid(common_box,GRID_BITS,bits)
    assert contains(regrid(box,bits,GRID_BITS),common_box) and contains(common_box,regrid(box,bits,GRID_BITS))
    target=coarse.ingress(x1,TARGET_GRID)
    rec={"schema":"cert-dyn-19-native-v1","checkpoint_sha256":base.SHA,"source_commit":base.SOURCE,
         "board":base.BOARD,"arm":args.arm,"grid_bits":GRID_BITS,"upstream_grid_bits":bits,"upstream_radius_grid":r,
         "upstream_radius":r/S,"target_radius_grid":TARGET_GRID,"input_dimension":x0.numel(),
         "input_box_sha256":box_digest(common_box),"wide_input_box_sha256":box_digest(box),"target_box_sha256":box_digest(target),
         "source_two_block_link_exact_fp32":True,"source_h_cycle_capture_count":len(events),
         "scope":"ideal-real two-block final H-update composition from identical common-grid input box, matched upstream image and centered/extra quadratic final readout; no earlier L/H trajectory, deployed FP32 rounding, correctness or independent-board claim",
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
    # Both final checkers receive the identical propagated box. Avoid
    # repeating the fixed target computation: containment is diagnostic.
    rec["stages"]["fixed_target"]={"status":"containment_only","admitted":link}
    save()
    good=set()
    for label,grid in (("direct_baseline",RatioGrid(GRID_BITS)),
                       ("centered_budget",BudgetGrid(GRID_BITS))):
        try:
            result=certify_final(upstream,model,selected,winners,native_hidden,native_logits,grid)
            assert result["input_box_sha256"]==rec["stages"]["upstream"]["output_box_sha256"]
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
