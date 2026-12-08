"""Adapter of the unchanged DYN-26 board coverage ledger.

Validate the exact operand-bridge identity and admission metadata before
checking the inherited board certificate. Actual endpoint recomputation
is performed by every admitted numerical consumer.
"""
import copy
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"cert_dyn_26"))
from board_ledger import audit as board_audit,synthetic_fixture,require,digest_string,CAP_NS,groups
from injection import OPERAND_RADIUS,RADII

def bridge_digest(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(",",":")).encode()).hexdigest()

def audit(producer,producer_sha,producer_ns,receipts,entry):
    require(producer["schema"]=="cert-dyn-27-producer-v1","producer bridge schema")
    require(producer["h_injection_call_count"]==7,"H injection call inventory")
    b=producer["bridge"]
    require(b["schema"]=="cert-dyn-27-bridge-v1" and b["primary_addition"]=="ideal_real","bridge schema")
    require(b["operand_radius_grid"]==OPERAND_RADIUS and b["sum_radius_grid"]==2*OPERAND_RADIUS,
            "bridge radius")
    require(b["coordinate_count"]==49664 and b["native_rn_even_parity"] is True,"operand parity")
    for k in ("left_operand_sha256","right_operand_sha256","native_injection_sha256"):
        require(digest_string(b[k]),"operand digest")
    require(producer["bridge_sha256"]==bridge_digest(b),"bridge digest")
    ds=b["diagnostics"]
    expected=[(r,mode) for r in RADII for mode in ("ideal_real","rn_even")]
    require([(v["operand_radius_grid"],v["addition"]) for v in ds]==expected,"bridge diagnostic roster")
    for v in ds:
        for target in ("primary","native_center"):
            count=v["outside_"+target+"_coordinates"]
            excess=v["maximum_"+("primary" if target=="primary" else "native")+"_excess_grid"]
            key="contained_in_primary" if target=="primary" else "contained_in_native_center_box"
            require(type(count) is int and 0<=count<=49664 and type(excess) is int and excess>=0,
                    "invalid containment counts")
            require(v[key]==(count==0)==(excess==0),"containment flag mismatch")
        require(type(v["maximum_image_width_grid"]) is int and v["maximum_image_width_grid"]>=0,"image width")
    require(next(v for v in ds if v["operand_radius_grid"]==OPERAND_RADIUS and v["addition"]=="ideal_real")["contained_in_primary"],
            "primary region self-containment")
    # The existing board ledger is purely a coverage/binding audit. Map
    # schemas in copies; preserve the original on-disk manifest hash.
    p=copy.copy(producer);p["schema"]="cert-dyn-26-producer-v1"
    rs=[]
    for item in receipts:
        r=copy.copy(item)
        if item["status"]=="completed":
            q=copy.copy(item["receipt"])
            require(q["schema"]=="cert-dyn-27-readout-v1","readout bridge schema")
            require(q["bridge_sha256"]==producer["bridge_sha256"],"readout bridge binding")
            q["schema"]="cert-dyn-26-readout-v1"
            r["receipt"]=q
        rs.append(r)
    result=board_audit(p,producer_sha,producer_ns,rs,entry)
    admitted=[v["operand_radius_grid"] for v in ds if v["addition"]=="rn_even" and v["contained_in_primary"]]
    result.update(ideal_real_operand_radius_grid=OPERAND_RADIUS,
                  ideal_real_operand_radius=OPERAND_RADIUS/(1<<30),
                  ideal_injection_full_board_certified=result["full_board_certified"],
                  rn_even_contained_operand_radii_grid=admitted,
                  rn_even_full_board_certified_operand_radii_grid=admitted if result["full_board_certified"] else [])
    return result

def fixture(seed):
    p,ps,pn,rs,e=synthetic_fixture(seed)
    p["schema"]="cert-dyn-27-producer-v1"
    p["h_injection_call_count"]=7
    b={"schema":"cert-dyn-27-bridge-v1","primary_addition":"ideal_real","operand_radius_grid":8,
       "sum_radius_grid":16,"coordinate_count":49664,"native_rn_even_parity":True,
       "left_operand_sha256":"a"*64,"right_operand_sha256":"b"*64,"native_injection_sha256":"c"*64,
       "diagnostics":[]}
    for r in RADII:
        for mode in ("ideal_real","rn_even"):
            inside=r<=8 if mode=="ideal_real" else r<=2
            b["diagnostics"].append({"operand_radius_grid":r,"addition":mode,
                "contained_in_primary":inside,"outside_primary_coordinates":0 if inside else 1,
                "maximum_primary_excess_grid":0 if inside else 1,
                "contained_in_native_center_box":False,"outside_native_center_coordinates":1,
                "maximum_native_excess_grid":1,"maximum_image_width_grid":4*r})
    p["bridge"]=b;p["bridge_sha256"]=bridge_digest(b)
    for item in rs:
        item["receipt"]["schema"]="cert-dyn-27-readout-v1"
        item["receipt"]["bridge_sha256"]=p["bridge_sha256"]
    return p,ps,pn,rs,e

def self_test():
    accepted=rejected=partial=0
    for seed in range(32):
        p,ps,pn,rs,e=fixture(seed)
        result=audit(p,ps,pn,rs,e)
        require(result["ideal_injection_full_board_certified"],"valid ideal bridge")
        require(result["rn_even_full_board_certified_operand_radii_grid"]==[0,1,2],"rounded link")
        accepted+=1
        for mut in range(6):
            pp=copy.deepcopy(p);rr=copy.deepcopy(rs)
            if mut==0: pp["h_injection_call_count"]=6
            if mut==1: pp["bridge"]["operand_radius_grid"]=9
            if mut==2: pp["bridge"]["native_rn_even_parity"]=False
            if mut==3: rr[0]["receipt"]["bridge_sha256"]="0"*64
            if mut==4: pp["bridge"]["diagnostics"].pop()
            if mut==5: pp["bridge"]["diagnostics"][1]["contained_in_primary"]=False
            if mut in (1,2,4,5): pp["bridge_sha256"]=bridge_digest(pp["bridge"])
            try: audit(pp,ps,pn,rr,e)
            except ValueError: rejected+=1
            else: raise AssertionError("invalid bridge accepted")
        rr=copy.deepcopy(rs);rr[-1]["status"]="timeout"
        result=audit(p,ps,pn,rr,e)
        require(not result["ideal_injection_full_board_certified"] and
                result["rn_even_full_board_certified_operand_radii_grid"]==[],"partial promoted")
        partial+=1
    return {"schema":"cert-dyn-27-bridge-ledger-audit-v1","valid_ledgers":accepted,
            "invalid_bridges_rejected":rejected,"partial_controls":partial}

if __name__=="__main__":
    print(json.dumps(self_test(),sort_keys=True))
