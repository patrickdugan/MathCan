"""Conservative whole-region difference bound for the ideal real TRM map.

Inputs: exact FP32-decoded checkpoint weights, fixed input embeddings,
ideal real softmax, SiLU, RMSNorm (epsilon=1/100000) and rotary sine/cosine.
This does not enclose the deployed FP32 rounding or prove model task accuracy.
The global radius is Frobenius norm over all tokens of each H/L state.
"""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import resource

SHA="932b5e0df4e90021c21a064d4e716154086c46fda7afa676ea294484a30e38c3"
SOURCE="d93fb15ec5d9e87caefb5a7c8c983d982ef08e6c"
P="_orig_mod.model.inner."
TOKENS=97
HIDDEN=512
HEADS=8
R=224
RMS_LIP=320

def ceil_sqrt(n):
    r=math.isqrt(n)
    return r+(r*r<n)

def ceil_q(x):
    return -(-x.numerator//x.denominator)

def bounds(m, b):
    """Return uniform integer block Lipschitz upper bound on ||input||_F<=b."""
    w,o,g,d=(m[k] for k in ("qkv","out","gate_up","down"))
    # Each rotary Q,K has norm bound 2w; head_dim=64, sqrt=8.
    # Row softmax L2 Lipschitz <=1 and matrix norm <=sqrt(97)<=10.
    head=10*w+w**3*b*b
    attn=3*head # sqrt(8)<3
    first=RMS_LIP*(1+o*attn)
    # RMS output F-norm <=R; on this ball SiLU'<=1+g*R/4.
    assert R%4==0
    mlp=g*g*R*(2+g*R//4)
    second=RMS_LIP*(1+d*mlp)
    return {"input_radius":b,"attention_gain":attn,"attention_residual_norm_gain":first,
            "mlp_product_gain":mlp,"mlp_residual_norm_gain":second,"total":first*second}

def cycle_gain(lip_l,lip_h,l_steps=6):
    # After j L updates: ||delta L_j||<=c||delta H||+d||delta L_0||.
    c,d=0,1
    for _ in range(l_steps):
        c,d=lip_l*(1+c),lip_l*d
    return [[lip_h*(1+c),lip_h*d],[c,d]]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("checkpoint",type=Path)
    args=ap.parse_args()
    h=hashlib.sha256()
    with args.checkpoint.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    if h.hexdigest()!=SHA:
        raise ValueError("checkpoint hash")
    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    sd=torch.load(args.checkpoint,map_location="cpu",weights_only=True)
    if P+"H_init" not in sd and "model" in sd:
        sd=sd["model"]
    def max_abs(t):
        x=t.float().detach().cpu()
        if not bool(torch.isfinite(x).all()):
            raise ValueError("nonfinite FP32-decoded weight")
        return Fraction(float(x.abs().max()))
    records=[]
    weights=[]
    suffixes={"qkv":"self_attn.qkv_proj.weight","out":"self_attn.o_proj.weight",
              "gate_up":"mlp.gate_up_proj.weight","down":"mlp.down_proj.weight"}
    expected={"qkv":(1536,512),"out":(512,512),"gate_up":(3072,512),"down":(512,1536)}
    for i in (0,1):
        m={}
        for name,suffix in suffixes.items():
            key=P+"L_level.layers."+str(i)+"."+suffix
            t=sd[key]
            assert tuple(t.shape)==expected[name],key
            ma=max_abs(t)
            # ||W||_op <= ||W||_F <= ceil(sqrt(numel))*max|W_ij|.
            upper=ceil_q(ceil_sqrt(t.numel())*ma)
            m[name]=upper
            records.append({"key":key,"shape":list(t.shape),"dtype":str(t.dtype),
                            "max_abs_exact":str(ma),"operator_upper":upper})
        weights.append(m)
    emb_keys=[P+"embed_tokens.embedding_weight",P+"puzzle_emb.weights"]
    assert tuple(sd[emb_keys[0]].shape)==(11,512)
    assert tuple(sd[emb_keys[1]].shape)==(1,512)
    emb_max=max(max_abs(sd[key]) for key in emb_keys)
    E=ceil_q(ceil_sqrt(HIDDEN)*ceil_sqrt(TOKENS*HIDDEN)*emb_max)
    assert R*R>=TOKENS*HIDDEN
    assert RMS_LIP*RMS_LIP>=100000
    second=bounds(weights[1],R)
    l_first=bounds(weights[0],2*R+E)
    h_first=bounds(weights[0],2*R)
    L=l_first["total"]*second["total"]
    H=h_first["total"]*second["total"]
    G=cycle_gain(L,H)
    assert all(x>=0 for row in G for x in row)
    # A nonnegative gain matrix with a diagonal >=1 cannot have a
    # positive weighted row-sum bound <1. This concerns this enclosure,
    # not the spectrum or stability of the native recurrent Jacobian.
    print(json.dumps({"checkpoint_sha256":SHA,"source_commit":SOURCE,
      "semantic_scope":"ideal real map on exact FP32-decoded weights; no deployed rounding bound",
      "whole_region":"both H and L have Frobenius norm <=224",
      "input_embedding_upper":E,"weight_norm_upper_bounds":records,
      "rms_output_radius":R,"rms_lipschitz_upper":RMS_LIP,
      "l_first_block":l_first,"h_first_block":h_first,"second_block":second,
      "L_level_gain":str(L),"H_level_gain":str(H),
      "cycle_comparison_matrix":[list(map(str,row)) for row in G],
      "analytic_invariance":True,
      "sufficient_contraction_witness":False if G[0][0]>=1 or G[1][1]>=1 else None,
      "gain_diagonal_decimal_digits":[len(str(G[0][0])),len(str(G[1][1]))],
      "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
      "qpu_seconds":0},indent=2))
if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
    main()
