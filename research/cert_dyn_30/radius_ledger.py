"""Bind the restricted rounded injection domain to every completed group."""
import copy
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"cert_dyn_28"))
from coverage_ledger import audit as board_audit,synthetic_fixture,require,digest_string,CAP_NS,groups

RADII=(40,48,64)
DOMAIN="finite_binary32_within_real_radius"
ADDITION="rn_even_fp32_operands"

def digest(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(",",":")).encode()).hexdigest()

def audit(producer,producer_sha,producer_ns,receipts,entry,radius):
    require(type(radius) is int and radius in RADII,'unsupported radius')
    require(producer["schema"]=="cert-dyn-30-producer-v1","producer schema")
    require(producer["h_injection_call_count"]==7,"H injection inventory")
    require(producer["radius_grid"]==radius and producer["region_kind"]==ADDITION,"producer domain")
    b=producer["bridge"]
    require(b["schema"]=="cert-dyn-30-lattice-v1" and b["primary_addition"]==ADDITION and
            b["operand_domain"]==DOMAIN and b["operand_radius_grid"]==radius,"lattice domain")
    require(b["coordinate_count"]==49664 and b["native_rn_even_parity"] is True and
            b["native_center_contained"] is True,"center parity")
    for k in ("left_operand_sha256","right_operand_sha256","native_injection_sha256"):
        require(digest_string(b[k]),"operand digest")
    require(producer["bridge_sha256"]==digest(b),"bridge digest")
    v=b["diagnostic"]
    require(v["operand_radius_grid"]==radius and v["addition"]==ADDITION,"diagnostic domain")
    for key in ("left_movable_coordinates","right_movable_coordinates","rounded_movable_coordinates",
                "outside_primary_coordinates","outside_native_center_coordinates"):
        require(type(v[key]) is int and 0<=v[key]<=49664,"coordinate count")
    for key in ("maximum_primary_excess_grid","maximum_native_excess_grid",
                "maximum_image_width_grid","maximum_rounded_span_grid_ceil"):
        require(type(v[key]) is int and v[key]>=0,"width diagnostic")
    require(v["contained_in_primary"]==(v["outside_primary_coordinates"]==0)==(v["maximum_primary_excess_grid"]==0),
            "primary containment flag")
    require(v["contained_in_native_center_box"]==(v["outside_native_center_coordinates"]==0)==(v["maximum_native_excess_grid"]==0),
            "native containment flag")
    p=copy.copy(producer);p["schema"]="cert-dyn-26-producer-v1"
    rs=[]
    for item in receipts:
        r=copy.copy(item)
        if r["status"]=="completed":
            q=copy.copy(r["receipt"])
            require(q["schema"]=="cert-dyn-30-readout-v1","readout schema")
            require(q["bridge_sha256"]==producer["bridge_sha256"],"readout bridge binding")
            q["schema"]="cert-dyn-26-readout-v1";r["receipt"]=q
        rs.append(r)
    outcome=board_audit(p,producer_sha,producer_ns,rs,entry,expected_radius_grid=radius)
    outcome.update(rounded_operand_radius_grid=radius,
                   rounded_operand_radius=radius/(1<<30),
                   rounded_fp32_operand_full_board_certified=outcome["full_board_certified"],
                   operand_domain=DOMAIN)
    return outcome

def fixture(seed,radius):
    p,ps,pn,rs,e=synthetic_fixture(seed)
    p.update(schema="cert-dyn-30-producer-v1",h_injection_call_count=7,
             radius_grid=radius,region_kind=ADDITION)
    b={"schema":"cert-dyn-30-lattice-v1","primary_addition":ADDITION,
       "operand_domain":DOMAIN,"operand_radius_grid":radius,"coordinate_count":49664,
       "native_rn_even_parity":True,"native_center_contained":True,
       "left_operand_sha256":"a"*64,"right_operand_sha256":"b"*64,"native_injection_sha256":"c"*64,
       "diagnostic":{"operand_radius_grid":radius,"addition":ADDITION,
         "left_movable_coordinates":600,"right_movable_coordinates":600,
         "rounded_movable_coordinates":120,"outside_primary_coordinates":21000,
         "outside_native_center_coordinates":30,"maximum_primary_excess_grid":496,
         "maximum_native_excess_grid":112,"maximum_image_width_grid":128,
         "maximum_rounded_span_grid_ceil":128,"contained_in_primary":False,
         "contained_in_native_center_box":False}}
    p["bridge"]=b;p["bridge_sha256"]=digest(b)
    for r in rs:
        r["receipt"]["schema"]="cert-dyn-30-readout-v1"
        r["receipt"]["bridge_sha256"]=p["bridge_sha256"]
    return p,ps,pn,rs,e

def self_test():
    valid=rejected=censored=0
    for i in range(96):
        radius=RADII[i//32]
        p,ps,pn,rs,e=fixture(i,radius)
        assert audit(p,ps,pn,rs,e,radius)["rounded_fp32_operand_full_board_certified"]
        valid+=1
        for j in range(6):
            pp=copy.deepcopy(p);rr=copy.deepcopy(rs)
            if j==0: pp["region_kind"]="ideal_real"
            if j==1: pp["bridge"]["operand_domain"]="all_reals"
            if j==2: pp["bridge"]["native_center_contained"]=False
            if j==3: pp["radius_grid"]=1
            if j==4: rr[0]["receipt"]["bridge_sha256"]="0"*64
            if j==5: pp["bridge"]["diagnostic"]["rounded_movable_coordinates"]=49665
            if j in (1,2,5):
                pp["bridge_sha256"]=digest(pp["bridge"])
                for r in rr: r["receipt"]["bridge_sha256"]=pp["bridge_sha256"]
            try: audit(pp,ps,pn,rr,e,radius)
            except ValueError: rejected+=1
            else: raise AssertionError("invalid sparse-domain ledger accepted")
        rr=copy.deepcopy(rs);rr[-1]["status"]="timeout"
        assert not audit(p,ps,pn,rr,e,radius)["rounded_fp32_operand_full_board_certified"]
        censored+=1
    return {"schema":"cert-dyn-30-ledger-audit-v1","valid":valid,"invalid_rejected":rejected,"timeout_controls":censored}

if __name__=="__main__":
    print(json.dumps(self_test(),sort_keys=True))
