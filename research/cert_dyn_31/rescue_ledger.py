"""Audit the exact parent evidence union with fixed singleton readouts.

The original DYN-30 ledger is independently replayed before this audit.
All admitted new signs must bind the same archived model, region and
upstream image; neither a failed nor a censored attempt contributes.
"""
import copy
import json
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"cert_dyn_30"))
from radius_ledger import audit as parent_audit,fixture,require,CAP_NS
from coverage_ledger import MARGINS

RADIUS=40
STATUSES={"completed","timeout","over_budget","overflow_rejected","process_failed",
          "not_admitted","missing_receipt","model_identity_mismatch"}

def audit(p,ps,pn,prior,targets,attempts,entry):
    require(type(pn) is int and 0<=pn<=CAP_NS,"producer budget")
    require(p["schema"]=="cert-dyn-30-producer-v1" and p["status"]=="completed" and
            p["radius_grid"]==RADIUS and p["root_id"]==entry["id"],"parent domain")
    old=prior["certified_indices"]
    require(old==sorted(set(old)) and all(type(c) is int and 0<=c<81 for c in old),"parent indices")
    require(prior["certified_cells"]==len(old),"parent count")
    require(targets==[i for i in range(81) if i not in old],"fixed complement roster")
    require(len(attempts)==len(targets),"attempt count")
    seen=set();rescued=[];rows=[]
    for a in attempts:
        c=a["cell"];status=a["status"];ns=a["wall_ns"]
        require(type(c) is int and c in targets and c not in seen,"attempt cell")
        seen.add(c)
        require(status in STATUSES,"unknown status")
        require(type(ns) is int and ns>=0 and a["path_ns"]==pn+ns,"path accounting")
        r=a.get("receipt")
        if status=="model_identity_mismatch":
            require(a["returncode"]==0 and a["path_ns"]<=CAP_NS and r and
                    r["schema"]=="cert-dyn-31-singleton-v1" and r["status"]==status and
                    r["root_id"]==p["root_id"] and r["cell"]==c and
                    r["producer_sha256"]==ps and r["archive_sha256"]==p["archive_sha256"] and
                    r["expected_model"]==p["model"] and r["observed_model"]!=p["model"],"mismatch receipt")
        row={"cell":c,"status":status,"wall_ns":ns,"path_ns":a["path_ns"],"certified":False}
        if status=="completed":
            require(a["returncode"]==0 and a["path_ns"]<=CAP_NS,"completed path cap")
            require(r and r["schema"]=="cert-dyn-31-singleton-v1" and
                    r["status"]=="completed" and r["root_id"]==p["root_id"] and
                    r["cell"]==c and r["cells"]==[c],"singleton receipt roster")
            for k in ("archive_sha256","input_box_sha256","output_box_sha256","model","bridge_sha256"):
                require(r[k]==p[k],"singleton custody: "+k)
            require(r["producer_sha256"]==ps,"manifest custody")
            d=r["readout"]
            require(d["status"]=="completed" and d["input_box_sha256"]==p["output_box_sha256"],"image custody")
            require(len(d["rows"])==1,"readout row count")
            v=d["rows"][0]
            require(v["cell"]==c and v["digit"]==int(entry["solution"][c]),"solution target")
            margins=[v[k] for k in MARGINS]
            require(all(type(m) is int for m in margins),"integer margins")
            ok=any(m>0 for m in margins)
            require(type(v["certified"]) is bool and v["certified"]==ok and
                    d["certified_labels"]==int(ok),"strict sign/count")
            row.update(certified=ok,digit=v["digit"],margins=dict(zip(MARGINS,margins)))
            if ok: rescued.append(c)
        rows.append(row)
    require(seen==set(targets),"missing attempt")
    indices=sorted(set(old)|set(rescued))
    require(len(indices)==len(old)+len(rescued),"union overlap")
    return {"prior_certified_cells":len(old),"rescue_target_count":len(targets),
            "rescued_cells":len(rescued),"rescued_indices":sorted(rescued),
            "evaluated_rescue_cells":sum(a["status"]=="completed" for a in attempts),
            "certified_cells":len(indices),"certified_indices":indices,
            "certified_blank_cells":sum(entry["board"][i]=="." for i in indices),
            "certified_given_cells":sum(entry["board"][i]!="." for i in indices),
            "full_board_certified":len(indices)==81,
            "unresolved_indices":[i for i in range(81) if i not in indices],
            "producer_wall_ns":pn,"new_worker_wall_ns":sum(a["wall_ns"] for a in attempts),
            "max_admitted_rescue_path_ns":max([0]+[a["path_ns"] for a in attempts if a["status"]=="completed"]),
            "rows":sorted(rows,key=lambda r:r["cell"])}

def synthetic(seed):
    p,ps,pn,rs,e=fixture(seed,RADIUS)
    # One evaluated negative cell and one eight-cell censored group.
    row=rs[0]["receipt"]["readout"]["rows"][0]
    for k in MARGINS: row[k]=0
    row["certified"]=False
    rs[0]["receipt"]["readout"]["certified_labels"]-=1
    rs[7]["status"]="timeout"
    old=parent_audit(p,ps,pn,rs,e,RADIUS)
    targets=[i for i in range(81) if i not in old["certified_indices"]]
    attempts=[]
    for c in targets:
        v={"cell":c,"digit":int(e["solution"][c]),"certified":True,
           **dict(zip(MARGINS,[-2,0,1,-4,-5,-6]))}
        r={"schema":"cert-dyn-31-singleton-v1","status":"completed","root_id":p["root_id"],
           "cell":c,"cells":[c],"producer_sha256":ps,
           **{k:p[k] for k in ("archive_sha256","input_box_sha256","output_box_sha256","model","bridge_sha256")},
           "readout":{"status":"completed","input_box_sha256":p["output_box_sha256"],
                      "certified_labels":1,"rows":[v]}}
        attempts.append({"cell":c,"status":"completed","returncode":0,"wall_ns":3_000_000_000,
                         "path_ns":pn+3_000_000_000,"receipt":r})
    return p,ps,pn,old,targets,attempts,e

def self_test():
    valid=invalid=timeout=zero=identity=0
    for seed in range(64):
        p,ps,pn,old,targets,rs,e=synthetic(seed)
        v=audit(p,ps,pn,old,targets,rs,e)
        assert v["full_board_certified"] and v["prior_certified_cells"]==72 and v["rescued_cells"]==9
        valid+=1
        for m in range(12):
            rr=copy.deepcopy(rs)
            if m==0: rr.pop()
            if m==1: rr[1]["cell"]=rr[0]["cell"]
            if m==2: rr[0]["receipt"]["producer_sha256"]="0"*64
            if m==3: rr[0]["receipt"]["output_box_sha256"]="0"*64
            if m==4: rr[0]["receipt"]["archive_sha256"]="0"*64
            if m==5: rr[0]["receipt"]["input_box_sha256"]="0"*64
            if m==6: rr[0]["receipt"]["bridge_sha256"]="0"*64
            if m==7: rr[0]["receipt"]["model"]={}
            if m==8: rr[0]["receipt"]["readout"]["rows"][0]["digit"]=0
            if m==9: rr[0]["receipt"]["readout"]["rows"][0]["certified"]=False
            if m==10: rr[0]["wall_ns"]=CAP_NS-pn+1;rr[0]["path_ns"]=CAP_NS+1
            if m==11: rr[0]["receipt"]["cells"]=[80]
            try: audit(p,ps,pn,old,targets,rr,e)
            except ValueError: invalid+=1
            else: raise AssertionError("malformed rescue admitted")
        rr=copy.deepcopy(rs);rr[0]["status"]="timeout"
        assert audit(p,ps,pn,old,targets,rr,e)["certified_cells"]==80
        timeout+=1
        rr=copy.deepcopy(rs);v=rr[0]["receipt"]["readout"]
        for k in MARGINS: v["rows"][0][k]=0
        v["rows"][0]["certified"]=False;v["certified_labels"]=0
        assert audit(p,ps,pn,old,targets,rr,e)["certified_cells"]==80
        zero+=1
        rr=copy.deepcopy(rs);rr[0]["status"]="model_identity_mismatch"
        rr[0]["receipt"]={"schema":"cert-dyn-31-singleton-v1","status":"model_identity_mismatch",
            "root_id":p["root_id"],"cell":rr[0]["cell"],"producer_sha256":ps,
            "archive_sha256":p["archive_sha256"],"expected_model":p["model"],"observed_model":{}}
        assert audit(p,ps,pn,old,targets,rr,e)["certified_cells"]==80
        identity+=1
    return {"schema":"cert-dyn-31-ledger-audit-v1","valid":valid,"invalid_rejected":invalid,
            "timeout_controls":timeout,"zero_margin_controls":zero,"identity_mismatch_controls":identity}

if __name__=="__main__":
    print(json.dumps(self_test(),sort_keys=True))
