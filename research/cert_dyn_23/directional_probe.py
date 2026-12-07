"""FP64 directional diagnostics for the ideal-real two-block proxy.

Floating point evaluations and point gradients are diagnostic only.
No gradient norm or finite sample constitutes a certified regional bound.
"""
import math
import time

def build_proxy(model,selected):
    import torch
    cos=model.cos.detach().double().unsqueeze(0)
    sin=model.sin.detach().double().unsqueeze(0)
    weights=[]
    for layer in model.layers:
        W=tuple(getattr(layer,name).weight.detach().double().T.contiguous()
                for name in ("qkv_proj","o_proj","gate_up_proj","down_proj"))
        assert all(getattr(layer,name).bias is None for name in
                   ("qkv_proj","o_proj","gate_up_proj","down_proj"))
        weights.append(W)
    head=model.lm_head.weight[2:11].detach().double().T.contiguous()
    assert model.lm_head.bias is None and len(weights)==2
    H=model.layers[0].num_heads
    D=model.layers[0].head_dim
    assert H==8 and D==64
    def rope(t):
        a,b=t.chunk(2,dim=-1)
        return t*cos+torch.cat((-b,a),dim=-1)*sin
    def rms(t):
        return t/torch.sqrt(t.square().mean(dim=-1,keepdim=True)+1/100000)
    def proxy(x):
        assert x.dtype==torch.float64 and tuple(x.shape)==(97,512)
        for qkv,out,gate_up,down in weights:
            q,k,v=[a.reshape(x.shape[0],H,D).transpose(0,1)
                   for a in (x@qkv).chunk(3,dim=-1)]
            q=rope(q);k=rope(k)
            p=torch.softmax(q@k.transpose(-1,-2)/math.sqrt(D),dim=-1)
            y=(p@v).transpose(0,1).reshape_as(x)
            h=rms(x+y@out)
            g,u=(h@gate_up).chunk(2,dim=-1)
            x=rms(h+(g*torch.sigmoid(g)*u)@down)
        return x[selected]@head
    return proxy

def margin_matrix(logits,winners):
    import torch
    assert tuple(logits.shape)==(8,9) and len(winners)==8
    rows=[]
    rivals=[]
    for i,w in enumerate(winners):
        js=[j for j in range(9) if j!=w]
        rivals.append(js)
        rows.append(logits[i,w]-logits[i,js])
    return torch.stack(rows),rivals

def probe(model,x0,selected,winners,native_logits,seed):
    import torch
    start=time.monotonic()
    proxy=build_proxy(model,selected)
    # The actual FP32 capture is exactly representable in binary64.
    x=x0.detach().double().clone().requires_grad_(True)
    y=proxy(x)
    assert bool(torch.isfinite(y).all())
    margins,rivals=margin_matrix(y,winners)
    center=margins.detach()
    native,_=margin_matrix(native_logits.detach().double(),winners)
    targets=center.argmin(dim=-1).tolist()
    directions=[];rows=[]
    for i,j in enumerate(targets):
        grad,=torch.autograd.grad(margins[i,j],x,retain_graph=i<7)
        assert bool(torch.isfinite(grad).all())
        direction=-grad.sign().detach()
        l1=float(grad.abs().sum())
        directional=float((grad*direction).sum())
        assert math.isclose(directional,-l1,rel_tol=1e-12,abs_tol=1e-12)
        directions.append(("gradient",i,direction))
        rows.append({"token_index":i,"competitor_digit":rivals[i][j]+1,
                     "center_margin":float(center[i,j]),
                     "gradient_l1":l1,
                     "gradient_l2":float(torch.linalg.vector_norm(grad)),
                     "gradient_max_abs":float(grad.abs().max())})
    # Random corners are fixed by root seed, independently of gradients.
    gen=torch.Generator(device="cpu").manual_seed(int(seed))
    for i in range(4):
        direction=2*torch.randint(0,2,x.shape,generator=gen,dtype=torch.int64)-1
        directions.append(("rademacher",i,direction.double()))
    samples=[]
    x=x.detach()
    for rg in (64,96):
        r=rg/(1<<30)
        for mode,i,d in directions:
            perturb=x+r*d
            # FP32 captures and the declared dyadic steps should be
            # representable exactly in binary64 over this bounded range.
            assert float((perturb-x).abs().max())<=r
            with torch.no_grad():
                out=proxy(perturb)
                mm,_=margin_matrix(out,winners)
                assert bool(torch.isfinite(mm).all())
                digits=out.argmax(-1).tolist()
                row={"radius_grid":rg,"mode":mode,"direction_index":i,
                     "minimum_sampled_margin":float(mm.min()),
                     "maximum_abs_margin_change":float((mm-center).abs().max()),
                     "changed_selected_labels":sum(a!=b for a,b in zip(digits,winners,strict=True))}
                if mode=="gradient":
                    j=targets[i]
                    row.update(target_margin_before=float(center[i,j]),
                               target_margin_after=float(mm[i,j]),
                               target_tangent_predicted_drop=r*rows[i]["gradient_l1"],
                               target_actual_drop=float(center[i,j]-mm[i,j]))
                samples.append(row)
    return {"schema":"cert-dyn-23-fp64-probe-v1",
            "scope":"uncertified FP64 ideal-real proxy evaluations and point derivatives; finite samples are not a robustness guarantee",
            "native_digits":[w+1 for w in winners],"fp64_center_digits":[w+1 for w in y.detach().argmax(-1).tolist()],
            "center_digit_agreement":sum(a==b for a,b in zip(y.detach().argmax(-1).tolist(),winners,strict=True)),
            "minimum_native_margin":float(native.min()),
            "minimum_fp64_center_margin":float(center.min()),
            "maximum_abs_native_fp64_logit_difference":float((y.detach()-native_logits.double()).abs().max()),
            "maximum_abs_native_fp64_margin_difference":float((center-native).abs().max()),
            "gradient_targets":rows,"samples":samples,
            "seconds":time.monotonic()-start}
