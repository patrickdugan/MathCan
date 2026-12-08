"""Strict composition audit for the shared-image full-board experiment.

The ledger validates custody, coverage, signs and resource accounting.
It assumes the trusted producer and numerical checker are sound; a hash
or a positive receipt alone does not independently verify the model map.
"""
import copy
import hashlib
import json

CAP_NS=25_000_000_000
MARGINS=("separate_grid","paired_grid","pre_rms_grid","fused_grid","taylor_grid",
         "scaled_surrogate_grid")

def groups():
    return [list(range(i,min(i+8,81))) for i in range(0,81,8)]

def require(condition,message):
    if not condition:
        raise ValueError(message)

def digest_string(x):
    return isinstance(x,str) and len(x)==64 and all(c in "0123456789abcdef" for c in x)

def audit(producer,producer_sha,producer_ns,receipts,entry,expected_radius_grid=16):
    """Only fully admitted readout groups contribute to the union."""
    require(producer["schema"]=="cert-dyn-26-producer-v1","producer schema")
    require(producer["status"]=="completed","producer status")
    require(producer["root_id"]==entry["id"] and producer["board"]==entry["board"],"root binding")
    require(producer["target_visit"]==12 and producer["radius_grid"]==expected_radius_grid and
            producer["grid_bits"]==30 and producer["wide_bits"]==36,"region protocol")
    require(producer["input_dimension"]==49664 and producer["query_count"]==97 and
            producer["source_h_cycle_capture_count"]==28 and
            producer["source_two_block_link_exact_fp32"] is True,"producer coverage")
    require(producer["solution_digits"]==[int(d) for d in entry["solution"]],"solution binding")
    require(type(producer_ns) is int and 0<=producer_ns<=CAP_NS,"producer budget")
    require(digest_string(producer_sha),"producer digest")
    for k in ("roster_sha256","input_box_sha256","output_box_sha256","wide_output_box_sha256",
              "center_box_sha256","archive_sha256"):
        require(digest_string(producer[k]),"bad producer digest: "+k)
    require(digest_string(producer["model"]["decoded_model_sha256"]),"model digest")
    gs=groups()
    require(len(receipts)==len(gs),"group count")
    seen=set()
    certified=[]
    resolved=[]
    group_summaries=[]
    statuses={"completed","timeout","over_budget","overflow_rejected","process_failed",
              "not_admitted","missing_receipt"}
    for item in receipts:
        g=item["group"]
        require(type(g) is int and 0<=g<len(gs) and g not in seen,"duplicate or invalid group")
        seen.add(g)
        cells=gs[g]
        require(item["cells"]==cells,"group roster")
        require(item["status"] in statuses,"unknown group status")
        ns=item["wall_ns"]
        require(type(ns) is int and ns>=0,"group wall time")
        require(item["path_ns"]==producer_ns+ns,"path accounting")
        if item["status"]!="completed":
            group_summaries.append({"group":g,"cells":cells,"status":item["status"],"wall_ns":ns,
                                    "path_ns":item["path_ns"],"certified":0})
            continue
        require(item["returncode"]==0 and item["path_ns"]<=CAP_NS,"completed group resource cap")
        r=item["receipt"]
        require(r["schema"]=="cert-dyn-26-readout-v1" and r["status"]=="completed","readout schema/status")
        require(r["root_id"]==producer["root_id"] and r["group"]==g and r["cells"]==cells,"readout roster")
        for k in ("archive_sha256","input_box_sha256","output_box_sha256","model"):
            require(r[k]==producer[k],"readout binding: "+k)
        require(r["producer_sha256"]==producer_sha,"producer manifest binding")
        readout=r["readout"]
        require(readout["status"]=="completed" and
                readout["input_box_sha256"]==producer["output_box_sha256"],"readout image binding")
        rows=readout["rows"]
        require(len(rows)==len(cells),"readout row count")
        count=0
        for cell,row in zip(cells,rows,strict=True):
            require(row["cell"]==cell and row["digit"]==int(entry["solution"][cell]),"readout target")
            margins=[row[k] for k in MARGINS]
            require(all(type(m) is int for m in margins),"noninteger margin")
            ok=any(m>0 for m in margins)
            require(type(row["certified"]) is bool and row["certified"]==ok,"strict-sign mismatch")
            if ok:
                certified.append(cell)
                count+=1
            resolved.append({"cell":cell,"digit":row["digit"],"certified":ok,"margins":dict(zip(MARGINS,margins))})
        require(readout["certified_labels"]==count,"readout count mismatch")
        group_summaries.append({"group":g,"cells":cells,"status":"completed","wall_ns":ns,
                                "path_ns":item["path_ns"],"certified":count})
    require(seen==set(range(len(gs))),"incomplete group inventory")
    require(len(set(certified))==len(certified),"duplicate certified cell")
    resolved.sort(key=lambda x:x["cell"])
    certified.sort()
    return {"planned_cells":81,"evaluated_cells":len(resolved),"certified_cells":len(certified),
            "certified_blank_cells":sum(entry["board"][i]=="." for i in certified),
            "blank_cells":entry["board"].count("."),
            "certified_given_cells":sum(entry["board"][i]!="." for i in certified),
            "full_board_certified":len(certified)==81,
            "all_groups_completed":all(x["status"]=="completed" for x in group_summaries),
            "completed_groups":sum(x["status"]=="completed" for x in group_summaries),
            "producer_wall_ns":producer_ns,"shared_total_wall_ns":producer_ns+sum(x["wall_ns"] for x in group_summaries),
            "max_admitted_path_ns":max([producer_ns]+[x["path_ns"] for x in group_summaries if x["status"]=="completed"]),
            "groups":sorted(group_summaries,key=lambda x:x["group"]),
            "certified_indices":certified,"rows":resolved}

def synthetic_fixture(seed):
    # These are synthetic coverage/sign records, not Sudoku solutions.
    h=lambda x:hashlib.sha256(str(x).encode()).hexdigest()
    entry={"id":f"test-{seed}","board":"."*81,"solution":"123456789"*9}
    p={"schema":"cert-dyn-26-producer-v1","status":"completed","root_id":entry["id"],
       "board":entry["board"],"solution_digits":[int(d) for d in entry["solution"]],
       "target_visit":12,"radius_grid":16,"grid_bits":30,"wide_bits":36,
       "input_dimension":49664,"query_count":97,"source_h_cycle_capture_count":28,
       "source_two_block_link_exact_fp32":True,"model":{"decoded_model_sha256":h("model")},
       **{k:h(k+str(seed)) for k in ("roster_sha256","input_box_sha256","output_box_sha256",
                                      "wide_output_box_sha256","center_box_sha256","archive_sha256")}}
    ps=h("producer"+str(seed));pn=12_000_000_000
    items=[]
    for g,cells in enumerate(groups()):
        rows=[{"cell":i,"digit":int(entry["solution"][i]),"certified":True,
               **dict(zip(MARGINS,[-2,0,1,-4,-5,-6]))} for i in cells]
        r={"schema":"cert-dyn-26-readout-v1","status":"completed","root_id":entry["id"],"group":g,"cells":cells,
           "producer_sha256":ps,**{k:p[k] for k in ("archive_sha256","input_box_sha256","output_box_sha256","model")},
           "readout":{"status":"completed","input_box_sha256":p["output_box_sha256"],"certified_labels":len(cells),"rows":rows}}
        items.append({"group":g,"cells":cells,"status":"completed","returncode":0,
                      "wall_ns":5_000_000_000,"path_ns":17_000_000_000,"receipt":r})
    return p,ps,pn,items,entry

def self_test():
    valid=rejects=censored=zero=0
    for seed in range(32):
        p,ps,pn,rs,e=synthetic_fixture(seed)
        a=audit(p,ps,pn,rs,e)
        require(a["full_board_certified"] and a["certified_cells"]==81,"valid ledger")
        valid+=1
        def missing(v): v.pop()
        def duplicate(v): v[10]["group"]=9
        def wrong_region(v): v[0]["receipt"]["input_box_sha256"]="0"*64
        def wrong_image(v): v[1]["receipt"]["output_box_sha256"]="0"*64
        def wrong_manifest(v): v[2]["receipt"]["producer_sha256"]="0"*64
        def wrong_model(v): v[3]["receipt"]["model"]={"decoded_model_sha256":"0"*64}
        def wrong_archive(v): v[4]["receipt"]["archive_sha256"]="0"*64
        def wrong_cell(v): v[5]["receipt"]["readout"]["rows"][0]["cell"]=0
        def wrong_digit(v): v[6]["receipt"]["readout"]["rows"][0]["digit"]=0
        def wrong_sign(v): v[7]["receipt"]["readout"]["rows"][0]["certified"]=False
        def over_budget(v): v[8]["wall_ns"]=CAP_NS-pn+1;v[8]["path_ns"]=CAP_NS+1
        def wrong_count(v): v[9]["receipt"]["readout"]["certified_labels"]=0
        for mutate in (missing,duplicate,wrong_region,wrong_image,wrong_manifest,wrong_model,wrong_archive,
                       wrong_cell,wrong_digit,wrong_sign,over_budget,wrong_count):
            v=copy.deepcopy(rs);mutate(v)
            try:
                audit(p,ps,pn,v,e)
            except ValueError:
                rejects+=1
            else:
                raise AssertionError("malformed ledger accepted")
        v=copy.deepcopy(rs);v[-1]["status"]="timeout"
        a=audit(p,ps,pn,v,e)
        require(not a["full_board_certified"] and a["certified_cells"]==80,"timeout promoted")
        censored+=1
        v=copy.deepcopy(rs)
        row=v[0]["receipt"]["readout"]["rows"][0]
        for k in MARGINS: row[k]=0
        row["certified"]=False;v[0]["receipt"]["readout"]["certified_labels"]-=1
        a=audit(p,ps,pn,v,e)
        require(not a["full_board_certified"] and a["certified_cells"]==80,"zero promoted")
        zero+=1
    return {"schema":"cert-dyn-26-python-ledger-audit-v1","valid_ledgers":valid,
            "invalid_ledgers_rejected":rejects,"timeout_controls":censored,"zero_margin_controls":zero}

if __name__=="__main__":
    print(json.dumps(self_test(),sort_keys=True))
