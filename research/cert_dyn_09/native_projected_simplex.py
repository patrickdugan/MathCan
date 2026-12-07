"""CERT-DYN-09: signed attention output projection inside the simplex.

The native map is the ideal-real final H block of a hash-pinned TRM.
All enclosures are conditional on a box at that block input. The output
projection is evaluated per head and per token before the simplex extrema.
No native FP32 rounding or upstream trajectory claim.
"""
import argparse
import json
import resource
import sys
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"cert_num_02_dyn_01"))
sys.path.insert(0,str(root/"cert_dyn_08"))
import native_interval_block as base
from native_interval_block import transform, part, add
from native_coordinate_rms import paired_margins
from native_simplex_attention import SimplexGrid, self_test as simplex_self_test

POWERS=[None,22,21,20,19,18,16,14]

class FusedGrid(SimplexGrid):
    """Intersection of ordinary simplex and projected-value simplex bounds."""
    def project_attention(self,p,v,out):
        torch=base.torch
        H,Q,T=p[0].shape
        D=v[0].shape[-1]
        O=out[0].shape[-1]
        assert v[0].shape==(H,T,D)
        assert out[0].shape==(H*D,O)

        # Original method: coordinatewise simplex followed by signed projection.
        # Keep it as an independent enclosure and take their intersection.
        raw=self.simplex_values(p,v)
        flat=transform(raw,lambda z:z.transpose(0,1).reshape(Q,H*D).contiguous())
        ordinary=self.matmul(flat,out)

        # The shared probability multiplies all coordinates within a head.
        # Move that head's fixed signed projection before the optimization.
        heads=transform(out,lambda z:z.reshape(H,D,O).contiguous())
        pv=self.matmul(v,heads) # [H,T,O], each entry a directed enclosure.
        lo=self._extreme(p,pv[0],False)
        hi=self._extreme(p,pv[1],True)
        if bool((lo>hi).any()):
            raise ArithmeticError("projected simplex inverted")
        # The original output projection sums head contributions.
        if H*max(base.imax(lo.abs()),base.imax(hi.abs()))>=base.LIMIT:
            raise OverflowError("projected head sum")
        direct=(lo.sum(dim=0),hi.sum(dim=0))
        result=(torch.maximum(ordinary[0],direct[0]),torch.minimum(ordinary[1],direct[1]))
        if bool((result[0]>result[1]).any()):
            raise ArithmeticError("independent enclosures disjoint")
        self.projection_stats={
            "ordinary_projection_width":self.width(ordinary),
            "fused_projection_width":self.width(direct),
            "intersection_projection_width":self.width(result),
            "strictly_tighter_coordinates":int(((result[1]-result[0])<(ordinary[1]-ordinary[0])).sum()),
            "coordinates":result[0].numel(),
            "head_token_projection_count":H*T*O,
            "simplex_extrema":2*H*Q*O
        }
        return flat,result

    def block(self,x,weights,cos,sin,selected):
        # x=[tokens,512], source weights in [out,in] order.
        w={k:transform(v,lambda z:z.T.contiguous()) for k,v in weights.items()}
        raw=self.matmul(x,w["qkv"])
        T,H,D=x[0].shape[0],8,64
        q,k,v=[transform(part(raw,(slice(None),slice(i*512,(i+1)*512))),
                lambda z:z.reshape(T,H,D).transpose(0,1).contiguous()) for i in range(3)]
        q=self.rope(q,cos,sin)
        k=self.rope(k,cos,sin)
        q=part(q,(slice(None),selected,slice(None)))
        score=self.divide_int(self.matmul(q,transform(k,lambda z:z.transpose(-1,-2).contiguous())),8)
        prob=self.softmax(score)
        value,attention=self.project_attention(prob,v,w["out"])
        h=self.rms(add(part(x,(selected,slice(None))),attention))
        gu=self.matmul(h,w["gate_up"])
        g=part(gu,(slice(None),slice(0,1536)))
        u=part(gu,(slice(None),slice(1536,None)))
        product=self.mul(self.silu(g),u)
        mlp=self.matmul(product,w["down"])
        result=self.rms(add(h,mlp))
        logits=self.matmul(result,w["head"])
        return result,logits,{"qkv":self.width(raw),"scores":self.width(score),
            "probabilities":self.width(prob),"attention_value":self.width(value),"attention_projection":self.width(attention),
            "post_attention_rms":self.width(h),"gate_up":self.width(gu),
            "silu_product":self.width(product),"post_mlp_rms":self.width(result),
            "digit_logits":self.width(logits)}


def self_test():
    simplex_self_test()
    torch=base.torch
    g=FusedGrid(30);S=g.S
    # A shared probability applied to two equal value coordinates.
    p=(torch.tensor([[[S//4,S//4]]],dtype=torch.int64),
       torch.tensor([[[3*S//4,3*S//4]]],dtype=torch.int64))
    v=g.point([[[-3*S,-3*S],[5*S,5*S]]])
    out=g.point([[S],[-S]])
    _,z=g.project_attention(p,v,out)
    assert int(z[0].item())==0==int(z[1].item())
    assert g.projection_stats["strictly_tighter_coordinates"]==1
    # A noncancelling projection with two independent heads.
    p=(torch.tensor([[[S//4,S//4]],[[S//4,S//4]]],dtype=torch.int64),
       torch.tensor([[[3*S//4,3*S//4]],[[3*S//4,3*S//4]]],dtype=torch.int64))
    v=g.point([[[-3*S],[S]],[[2*S],[6*S]]])
    out=g.point([[S],[-S]])
    _,z=g.project_attention(p,v,out)
    # head 0 range [-2,0]; head 1 range [3,5]; signed sum [-7,-3].
    assert int(z[0].item())==-7*S and int(z[1].item())==-3*S

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    ap.add_argument("source_root",type=Path)
    ap.add_argument("--arm",type=int,choices=range(len(POWERS)),required=True)
    args=ap.parse_args()
    import torch
    base.torch=torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    self_test()
    if base.digest(args.checkpoint)!=base.SHA:
        raise ValueError("checkpoint custody mismatch")
    sys.path.insert(0,str(args.source_root.resolve()))
    from torch.nn.attention import sdpa_kernel,SDPBackend
    from mechinterp.loopscope02.scripts.trm_sudoku import PureSudokuTRM,encode_questions
    model=PureSudokuTRM.from_state_dict(torch.load(args.checkpoint,map_location="cpu",weights_only=True),
        dtype=torch.float32).eval()
    model.requires_grad_(False)
    model.h_cycles=1
    captured={}
    block=model.layers[-1]
    def pre(_module,inputs):
        captured["input"]=inputs[0].detach().clone()
    def post(_module,inputs,output):
        captured["output"]=output.detach().clone()
    h1=block.register_forward_pre_hook(pre);h2=block.register_forward_hook(post)
    with torch.no_grad(),sdpa_kernel(SDPBackend.MATH):
        try:
            zh,zl=model.init_states(1)
            emb=model.encode_inputs(encode_questions([base.BOARD],"cpu"))
            zh,zl=model.act_step(zh,zl,emb)
        finally:
            h1.remove();h2.remove()
        assert torch.equal(zh,captured["output"])
        selected=[model.puzzle_emb_len+i for i in base.CELLS]
        x=captured["input"][0]
        native_h=zh[0,selected]
        native_logits=model.digit_logits(zh)[0,base.CELLS]
        winners=native_logits.argmax(dim=-1).tolist()
    source_weights={"qkv":block.qkv_proj.weight,"out":block.o_proj.weight,
        "gate_up":block.gate_up_proj.weight,"down":block.down_proj.weight,
        "head":model.lm_head.weight[2:11]}
    assert tuple(x.shape)==(97,512)
    assert model.lm_head.bias is None
    S=1<<30
    p=POWERS[args.arm]
    r=0 if p is None else 1<<(30-p)
    rows=[]
    for label,grid in [("simplex_attention",SimplexGrid(30)),("projected_simplex",FusedGrid(30))]:
        start=time.monotonic()
        try:
            weights={k:grid.ingress(v) for k,v in source_weights.items()}
            co=grid.ingress(model.cos.unsqueeze(0));si=grid.ingress(model.sin.unsqueeze(0))
            last_rms=[]
            original_rms=grid.rms
            def capture_rms(a):
                last_rms.append(a)
                return original_rms(a)
            grid.rms=capture_rms
            z,logits,widths=grid.block(grid.ingress(x,r),weights,co,si,selected)
            assert len(last_rms)==2
            assert all(bool((v[0]<=v[1]).all()) for v in (z,logits))
            paired=paired_margins(grid,z,weights["head"],winners)
            # The last RMS normalization multiplies every head logit at a
            # given token by the same strictly positive real factor.
            pre_rms=paired_margins(grid,last_rms[-1],weights["head"],winners)
            margins=[]
            for i,w in enumerate(winners):
                m=int(logits[0][i,w])-max(int(logits[1][i,j]) for j in range(9) if j!=w)
                margins.append({"cell":base.CELLS[i],"digit":w+1,
                                "separate_margin_grid":m,"paired_margin_grid":paired[i],
                                "combined_margin_grid":max(m,paired[i]),
                                "pre_rms_margin_grid":pre_rms[i],
                                "certified_via_any":max(m,paired[i],pre_rms[i])>0})
            rows.append({"method":label,"status":"completed","separate_certified":sum(v["separate_margin_grid"]>0 for v in margins),
                         "combined_certified":sum(v["combined_margin_grid"]>0 for v in margins),
                         "pre_rms_certified":sum(v["pre_rms_margin_grid"]>0 for v in margins),
                         "any_certified":sum(v["certified_via_any"] for v in margins),
                         "minimum_pre_rms_margin_grid":min(v["pre_rms_margin_grid"] for v in margins),
                         "minimum_separate_margin_grid":min(v["separate_margin_grid"] for v in margins),
                         "minimum_combined_margin_grid":min(v["combined_margin_grid"] for v in margins),
                         "native_hidden_enclosed":grid.contains_float(z,native_h),
                         "native_logits_enclosed":grid.contains_float(logits,native_logits),
                         "widths":widths,"simplex_stats":getattr(grid,"simplex_stats",None),"projection_stats":getattr(grid,"projection_stats",None),"rows":margins,"seconds":time.monotonic()-start})
        except OverflowError as e:
            rows.append({"method":label,"status":"overflow_rejected","reason":str(e),
                         "seconds":time.monotonic()-start})
    print(json.dumps({"schema":"cert-dyn-09-native-v1","checkpoint_sha256":base.SHA,
          "source_commit":base.SOURCE,"board":base.BOARD,"arm":args.arm,"radius_grid":r,
          "radius":r/S,"grid_bits":30,"input_dimension":x.numel(),"rows":rows,
          "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "scope":"ideal-real final H block plus digit readout, conditional input box, exact probability normalization and signed headwise projection; no deployed rounding, upstream trajectory or puzzle correctness certificate"},indent=2))

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
