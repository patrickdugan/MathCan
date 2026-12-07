"""CERT-DYN-17: link two native transformer blocks through a certified box.

The claim starts at the first block's captured input of the H update.
There is no claim about how preceding L updates reached that input or
about deployed FP32 execution. All model operators use ideal real
semantics with the exact decoded FP32 weights and stored RoPE constants.
"""
import argparse
import hashlib
import json
import math
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
for name in ("cert_num_02_dyn_01","cert_dyn_08","cert_dyn_09","cert_dyn_10","cert_dyn_11","cert_dyn_12","cert_dyn_13","cert_dyn_14","cert_dyn_15"):
    sys.path.insert(0,str(root/name))
import native_interval_block as base
from native_interval_block import transform,part,add,neg
from native_coordinate_rms import paired_margins
from native_projected_simplex import FusedGrid
from guarded_exact_dot import ExactDotMixin
from native_ratio_fused_value import RatioGrid,self_test as ratio_self_test

GRID_BITS=30
# Fixed upstream radii: 0, 2^-28, 2^-26, 2^-24, 2^-22, 2^-20.
RADII_GRID=[0,4,16,64,256,1024]
TARGET_GRID=7<<15
CHUNK=8

def assert_box(a,shape=None):
    if len(a)!=2 or a[0].shape!=a[1].shape:
        raise ValueError("interval shape")
    if shape is not None and tuple(a[0].shape)!=tuple(shape):
        raise ValueError("expected interval dimensions")
    if bool((a[0]>a[1]).any()):
        raise ValueError("inverted interval")

def contains(outer,inner):
    assert_box(outer);assert_box(inner)
    if outer[0].shape!=inner[0].shape:
        raise ValueError("box link shape mismatch")
    return bool(((outer[0]<=inner[0])&(inner[1]<=outer[1])).all())

def box_digest(a):
    # Explicit little-endian signed int64 encoding plus dimensions.
    h=hashlib.sha256()
    h.update(json.dumps(list(a[0].shape),separators=(",",":")).encode("ascii"))
    for t in a:
        h.update(t.detach().cpu().contiguous().numpy().astype("<i8",copy=False).tobytes())
    return h.hexdigest()

class LinkGrid(ExactDotMixin,FusedGrid):
    """Query-chunked all-token enclosure; never drops any key/value token."""
    def forward_all(self,x,weights,cos,sin,heads=8,chunk=CHUNK):
        torch=base.torch
        assert_box(x)
        T,Hid=x[0].shape
        H=heads
        D=Hid//H
        scale=math.isqrt(D)
        assert H*D==Hid and scale*scale==D
        assert chunk>0
        w={k:transform(v,lambda z:z.T.contiguous()) for k,v in weights.items()}
        I=w["down"][0].shape[0]
        assert w["qkv"][0].shape==(Hid,3*Hid)
        assert w["out"][0].shape==(Hid,Hid)
        assert w["gate_up"][0].shape==(Hid,2*I) and w["down"][0].shape==(I,Hid)
        raw=self.matmul(x,w["qkv"])
        q,k,v=[transform(part(raw,(slice(None),slice(i*Hid,(i+1)*Hid))),
                         lambda z:z.reshape(T,H,D).transpose(0,1).contiguous())
               for i in range(3)]
        q=self.rope(q,cos,sin);k=self.rope(k,cos,sin)
        kt=transform(k,lambda z:z.transpose(-1,-2).contiguous())
        oh=transform(w["out"],lambda z:z.reshape(H,D,Hid).contiguous())
        pv0=self.matmul(v,oh)
        # Signed precomposition of each output-coordinate value map,
        # as in DYN-15, now for all hidden coordinates.
        vw=transform(part(w["qkv"],(slice(None),slice(2*Hid,3*Hid))),
                     lambda z:z.reshape(Hid,H,D).permute(1,0,2).contiguous())
        fused_w=self.matmul(vw,oh)
        pv1=self.matmul(x,fused_w)
        assert pv0[0].shape==pv1[0].shape==(H,T,Hid)
        pv=(torch.maximum(pv0[0],pv1[0]),torch.minimum(pv0[1],pv1[1]))
        assert_box(pv)
        lo=[];hi=[];rows=[]
        start=time.monotonic()
        for i in range(0,T,chunk):
            ts=time.monotonic()
            j=min(T,i+chunk)
            qs=part(q,(slice(None),slice(i,j),slice(None)))
            score=self.divide_int(self.matmul(qs,kt),scale)
            prob=self.softmax(score)
            raw_att=self.simplex_values(prob,v)
            flat=transform(raw_att,lambda z:z.transpose(0,1).reshape(j-i,Hid).contiguous())
            ordinary=self.matmul(flat,w["out"])
            l=self._extreme(prob,pv[0],False)
            u=self._extreme(prob,pv[1],True)
            if H*max(base.imax(l.abs()),base.imax(u.abs()))>=base.LIMIT:
                raise OverflowError("all-token head sum")
            direct=l.sum(dim=0),u.sum(dim=0)
            att=(torch.maximum(ordinary[0],direct[0]),torch.minimum(ordinary[1],direct[1]))
            assert_box(att,(j-i,Hid))
            h=self.rms(add(part(x,slice(i,j)),att))
            gu=self.matmul(h,w["gate_up"])
            g=part(gu,(slice(None),slice(0,I)))
            up=part(gu,(slice(None),slice(I,None)))
            mlp=self.matmul(self.mul(self.silu(g),up),w["down"])
            z=self.rms(add(h,mlp))
            assert_box(z,(j-i,Hid))
            lo.append(z[0]);hi.append(z[1])
            rows.append({"first_query":i,"last_query_exclusive":j,"key_count":T,
                         "score_width":self.width(score),"attention_width":self.width(att),
                         "post_attention_width":self.width(h),"block_output_width":self.width(z),
                         "seconds":time.monotonic()-ts})
        result=torch.cat(lo,dim=0),torch.cat(hi,dim=0)
        assert_box(result,(T,Hid))
        return result,{"query_count":T,"chunk_size":chunk,"chunks":rows,
                       "qkv_width":self.width(raw),"projected_value_width":self.width(pv),
                       "output_width":self.width(result),"fast_dots":getattr(self,"fast_dots",0),
                       "integer_dots":getattr(self,"integer_dots",0),
                       "chunk_seconds":time.monotonic()-start}

def self_test():
    ratio_self_test()
    torch=base.torch
    g=LinkGrid(GRID_BITS);S=g.S
    # One head, four hidden features. Zero block projections leave two
    # consecutive RMS normalizations. Every query is included.
    zero=lambda a,b:g.point([[0]*b]*a)
    W={"qkv":zero(12,4),"out":zero(4,4),"gate_up":zero(8,4),"down":zero(4,4)}
    X=g.point([[S,0,0,0],[0,S,0,0],[0,0,S,0]])
    c=g.point([[[S]*4]*3]);s=g.point([[[0]*4]*3])
    a,stats=g.forward_all(X,W,c,s,heads=1,chunk=2)
    b,_=g.forward_all(X,W,c,s,heads=1,chunk=3)
    assert bool((a[0]==b[0]).all()) and bool((a[1]==b[1]).all())
    assert stats["query_count"]==3 and [r["key_count"] for r in stats["chunks"]]==[3,3]
    expected=X[0].double()/S
    for _ in range(2):
        expected=expected/torch.sqrt(expected.square().mean(-1,keepdim=True)+1e-5)
    assert g.contains_float(a,expected)
    assert contains(a,a)
    bad=(a[0].clone(),a[1].clone())
    bad[0][0,1]+=1;bad[1][0,1]+=1
    assert not contains(bad,a)

def source_weights(block,head=None):
    W={"qkv":block.qkv_proj.weight,"out":block.o_proj.weight,
       "gate_up":block.gate_up_proj.weight,"down":block.down_proj.weight}
    assert all(getattr(block,k).bias is None for k in
               ("qkv_proj","o_proj","gate_up_proj","down_proj"))
    if head is not None:
        assert head.bias is None
        W["head"]=head.weight[2:11]
    return W

def certify_final(box,model,selected,winners,native_hidden,native_logits):
    """The exact DYN-15 sufficient tests, independently replayed."""
    grid=RatioGrid(GRID_BITS)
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
        rows.append({"cell":base.CELLS[i],"digit":w+1,"certified":any(m>0 for m in margins),
                     "separate_grid":separate,"paired_grid":paired[i],"pre_rms_grid":pre[i],
                     "fused_grid":fused[i],"taylor_grid":tay[i],"scaled_surrogate_grid":trans[i]})
    return {"status":"completed","input_box_sha256":box_digest(box),
            "certified_labels":sum(r["certified"] for r in rows),"rows":rows,
            "native_hidden_enclosed":grid.contains_float(z,native_hidden),
            "native_logits_enclosed":grid.contains_float(logits,native_logits),
            "widths":widths,"quadratic_stats":grid.quadratic_stats,
            "ratio_stats":grid.ratio_stats,"seconds":time.monotonic()-start}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(len(RADII_GRID)),required=True)
    ap.add_argument("--partial",type=Path)
    args=ap.parse_args()
    import torch
    base.torch=torch
    torch.set_num_threads(1);torch.set_num_interop_threads(1)
    self_test()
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
    g=LinkGrid(GRID_BITS);S=g.S;r=RADII_GRID[args.arm]
    begin=time.monotonic()
    box=g.ingress(x0,r)
    target=g.ingress(x1,TARGET_GRID)
    rec={"schema":"cert-dyn-17-native-v1","checkpoint_sha256":base.SHA,"source_commit":base.SOURCE,
         "board":base.BOARD,"arm":args.arm,"grid_bits":GRID_BITS,"upstream_radius_grid":r,
         "upstream_radius":r/S,"target_radius_grid":TARGET_GRID,"input_dimension":x0.numel(),
         "input_box_sha256":box_digest(box),"target_box_sha256":box_digest(target),
         "source_two_block_link_exact_fp32":True,"source_h_cycle_capture_count":len(events),
         "scope":"ideal-real two-block final H-update composition from conditional first-block input box; no earlier L/H trajectory, deployed FP32 rounding, correctness or independent-board claim",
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
        upstream,details=g.forward_all(box,W,cos,sin)
        # Diagnostic radius needed to contain the entire propagated box.
        # Ingress center endpoints account for exact outward grid rounding.
        center=g.ingress(x1,0)
        required=max(0,int((center[0]-upstream[0]).max()),int((upstream[1]-center[1]).max()))
        link=contains(target,upstream)
        rec["stages"]["upstream"]={"status":"completed","seconds":time.monotonic()-t,
            "all_coordinates":upstream[0].numel(),"output_box_sha256":box_digest(upstream),
            "native_center_enclosed":g.contains_float(upstream,x1),"target_contains_upstream":link,
            "required_target_radius_grid":required,"required_target_radius":required/S,
            "details":details}
        rec["status"]="upstream_completed";save()
    except OverflowError as e:
        rec["stages"]["upstream"]={"status":"overflow_rejected","reason":str(e)}
        rec["status"]="completed";save()
        print(json.dumps(rec,indent=2));return
    # Only use a target certificate after checking exact interval inclusion.
    if link:
        try:
            rec["stages"]["fixed_target"]=certify_final(target,model,selected,winners,native_hidden,native_logits)
            assert rec["stages"]["fixed_target"]["input_box_sha256"]==rec["target_box_sha256"]
            rec["linked_labels"]=rec["stages"]["fixed_target"]["certified_labels"]
        except OverflowError as e:
            rec["stages"]["fixed_target"]={"status":"overflow_rejected","reason":str(e)}
    else:
        rec["stages"]["fixed_target"]={"status":"link_not_admitted"}
    save()
    # The directly propagated box can certify more labels even when a
    # symmetric target cube is insufficient. Preserve target successes.
    try:
        direct=certify_final(upstream,model,selected,winners,native_hidden,native_logits)
        assert direct["input_box_sha256"]==rec["stages"]["upstream"]["output_box_sha256"]
        rec["stages"]["direct"]=direct
        good={r["cell"] for r in direct["rows"] if r["certified"]}
        fixed=rec["stages"]["fixed_target"]
        if fixed["status"]=="completed":
            good.update(r["cell"] for r in fixed["rows"] if r["certified"])
        rec["linked_labels"]=len(good)
    except OverflowError as e:
        rec["stages"]["direct"]={"status":"overflow_rejected","reason":str(e)}
    rec["status"]="completed";save()
    print(json.dumps(rec,indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
