"""CERT-DYN-20: dependency-aware first-block gated activation enclosure.

Compare original vs polarized upstream arithmetic on identical declared
30-bit input boxes lifted to the 36-bit grid. Keep the same downstream
BudgetGrid and all conditional ideal-real model semantics.
"""
import argparse
import json
import math
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"cert_dyn_19"))
from native_centered_link import (base,LinkGrid,WideGrid,regrid,contains,assert_box,
    box_digest,source_weights,GRID_BITS,TARGET_GRID,BudgetGrid,certify_final,
    self_test as parent_self_test)
from native_interval_block import transform,part,add,neg,cat
from native_two_block_link import CHUNK

# Independent capped processes for each matched upstream method and radius.
ARMS=[(36,r,method) for r in (0,96,128,160,192,256)
      for method in ("original","polarized")]

class PolarizedWideGrid(WideGrid):
    @staticmethod
    def absolute(x):
        return base.torch.maximum(x[0].abs(),x[1].abs())

    def upper_product(self,a,b):
        if int(a.min())<0 or int(b.min())<0:
            raise ValueError("absolute-product domain")
        return self.mul((a,a),(b,b))[1]

    @staticmethod
    def intersection(a,b):
        torch=base.torch
        result=torch.maximum(a[0],b[0]),torch.minimum(a[1],b[1])
        assert_box(result)
        return result

    @staticmethod
    def width_sum_grid(a):
        width=a[1]-a[0]
        if int(width.min())<0:
            raise ArithmeticError("negative interval width")
        # Sum with exact Python integers to avoid signed int64 overflow.
        return sum(width.reshape(-1).tolist())

    def gated_product(self,h,gate_up,polarized,I,naive,up):
        """Outward enclosure of f(Gh)*Uh, intersected with the old one.

        h0 is an exact grid point in h. Retain the actual affine dependence
        of delta g +/- delta u by composing their signed weight rows first.
        The scalar SiLU Taylor remainder uses the DYN-13 global |f''|<=1/2.
        """
        torch=base.torch
        S=self.S
        hc=base.floor_div(self._sum_checked(h[0],h[1]),2)
        h0=(hc,hc);dh=add(h,neg(h0))
        assert bool(((dh[0]<=0)&(dh[1]>=0)).all())
        center=self.matmul(h0,gate_up)
        delta=self.matmul(dh,polarized)
        g0=part(center,(slice(None),slice(0,I)))
        u0=part(center,(slice(None),slice(I,None)))
        dg,du,dp,dm=[part(delta,(slice(None),slice(j*I,(j+1)*I))) for j in range(4)]
        sig=(self.sigmoid_at(g0[0])[0],self.sigmoid_at(g0[1])[1])
        one=torch.full_like(sig[0],S)
        f0=self.mul(g0,sig)
        fp=add(sig,self.mul(g0,self.mul(sig,add((one,one),neg(sig)))))
        a=self.mul(fp,u0);b=f0
        ordinary=self.mul(f0,u0)
        lin0=add(self.mul(a,dg),self.mul(b,du))
        lin1=add(self.mul(self.divide_int(add(a,b),2),dp),
                 self.mul(self.divide_int(add(a,neg(b)),2),dm))
        linear=self.intersection(lin0,lin1)
        ag=self.absolute(dg);au=self.absolute(du)
        # |f'(g0) dg du| + (1/4)|dg|²|u| bounds the gated-product
        # Taylor remainder. up encloses the actual endpoint u.
        e1=self.upper_product(self.upper_product(self.absolute(fp),ag),au)
        e2=base.ceil_div(self.upper_product(self.upper_product(ag,ag),self.absolute(up)),4)
        R=self._sum_checked(e1,e2)
        err=(-R,R)
        old_taylor=self.intersection(naive,add(add(ordinary,lin0),err))
        result=self.intersection(old_taylor,add(add(ordinary,linear),err))
        nw=naive[1]-naive[0];ow=old_taylor[1]-old_taylor[0];rw=result[1]-result[0]
        stats={"coordinates":nw.numel(),
               "linear_tightened":int(((linear[1]-linear[0])<(lin0[1]-lin0[0])).sum()),
               "product_tightened":int((rw<nw).sum()),
               "polarized_extra_tightened":int((rw<ow).sum()),
               "naive_width_sum_grid":self.width_sum_grid(naive),
               "ordinary_width_sum_grid":self.width_sum_grid(old_taylor),
               "polarized_width_sum_grid":self.width_sum_grid(result),
               "naive_max_width":self.width(naive),
               "ordinary_max_width":self.width(old_taylor),
               "polarized_max_width":self.width(result),
               "maximum_remainder_grid":int(R.max())}
        return result,stats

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
        gate_up=w["gate_up"]
        G=part(gate_up,(slice(None),slice(0,I)))
        U=part(gate_up,(slice(None),slice(I,None)))
        polarized=cat([gate_up,add(G,U),add(G,neg(U))],axis=-1)
        assert polarized[0].shape==(Hid,4*I)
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
            original_product=self.mul(self.silu(g),up)
            product,product_stats=self.gated_product(h,gate_up,polarized,I,original_product,up)
            mlp=self.matmul(product,w["down"])
            z=self.rms(add(h,mlp))
            assert_box(z,(j-i,Hid))
            lo.append(z[0]);hi.append(z[1])
            rows.append({"first_query":i,"last_query_exclusive":j,"key_count":T,
                         "score_width":self.width(score),"attention_width":self.width(att),
                         "post_attention_width":self.width(h),"block_output_width":self.width(z),
                         "product_stats":product_stats,
                         "seconds":time.monotonic()-ts})
        result=torch.cat(lo,dim=0),torch.cat(hi,dim=0)
        assert_box(result,(T,Hid))
        totals={k:sum(row["product_stats"][k] for row in rows) for k in
                ("coordinates","linear_tightened","product_tightened","polarized_extra_tightened",
                 "naive_width_sum_grid","ordinary_width_sum_grid","polarized_width_sum_grid")}
        return result,{"product_totals":totals,"query_count":T,"chunk_size":chunk,"chunks":rows,
                       "qkv_width":self.width(raw),"projected_value_width":self.width(pv),
                       "output_width":self.width(result),"fast_dots":getattr(self,"fast_dots",0),
                       "integer_dots":getattr(self,"integer_dots",0),
                       "chunk_seconds":time.monotonic()-start}


def self_test(bits):
    parent_self_test(bits)
    torch=base.torch
    g=PolarizedWideGrid(bits);S=g.S
    # Exact joint-deviation cancellation for equal rows.
    dh=(torch.tensor([[-S//16,-S//8]],dtype=torch.int64),
        torch.tensor([[S//16,S//8]],dtype=torch.int64))
    G=g.point([[S],[2*S]])
    assert all(int(x.item())==0 for x in g.matmul(dh,add(G,neg(G))))
    # Small nonzero SiLU gated-product point diagnostics over a box.
    h=(torch.tensor([[S//4,S//2]],dtype=torch.int64),
       torch.tensor([[S//2,3*S//4]],dtype=torch.int64))
    G=g.point([[S],[-S//2]]);U=g.point([[-S//2],[S]])
    W=cat([G,U])
    P=cat([W,add(G,U),add(G,neg(U))])
    gu=g.matmul(h,W)
    gate=part(gu,(slice(None),slice(0,1)))
    up=part(gu,(slice(None),slice(1,None)))
    naive=g.mul(g.silu(gate),up)
    out,stats=g.gated_product(h,W,P,1,naive,up)
    assert contains(naive,out)
    assert stats["coordinates"]==1
    for i in range(5):
        for j in range(5):
            x=torch.tensor([[.25+i/16,.5+j/16]],dtype=torch.float64)
            a=x@torch.tensor([[1.],[-.5]],dtype=torch.float64)
            b=x@torch.tensor([[-.5],[1.]],dtype=torch.float64)
            value=a*torch.sigmoid(a)*b
            assert g.contains_float(out,value)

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
    bits,r,method=ARMS[args.arm]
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
    g=PolarizedWideGrid(bits) if method=="polarized" else WideGrid(bits)
    coarse=LinkGrid(GRID_BITS);S=coarse.S
    begin=time.monotonic()
    common_box=coarse.ingress(x0,r)
    box=regrid(common_box,GRID_BITS,bits)
    assert contains(regrid(box,bits,GRID_BITS),common_box) and contains(common_box,regrid(box,bits,GRID_BITS))
    target=coarse.ingress(x1,TARGET_GRID)
    rec={"schema":"cert-dyn-20-native-v1","checkpoint_sha256":base.SHA,"source_commit":base.SOURCE,
         "board":base.BOARD,"arm":args.arm,"upstream_method":method,"grid_bits":GRID_BITS,"upstream_grid_bits":bits,"upstream_radius_grid":r,
         "upstream_radius":r/S,"target_radius_grid":TARGET_GRID,"input_dimension":x0.numel(),
         "input_box_sha256":box_digest(common_box),"wide_input_box_sha256":box_digest(box),"target_box_sha256":box_digest(target),
         "source_two_block_link_exact_fp32":True,"source_h_cycle_capture_count":len(events),
         "scope":"ideal-real two-block final H-update composition from identical common-grid input box, matched upstream gated-product enclosure and unchanged centered/extra quadratic final readout; no earlier L/H trajectory, deployed FP32 rounding, correctness or independent-board claim",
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
