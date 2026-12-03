"""Capped exact sparse replay without allocating the block or its powers."""
import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path
from random import Random
import resource
import time

from .normalized import G, ONE, parameters, delayed_boundary_pair, propose, verify
from research.isp09.structured import uniform_reach


def run():
    rows=[]
    for m in (1,3,7,39,401,1_000_000):
        p=parameters(m)
        Q=p["dimension"]
        pairs=[("delayed",*delayed_boundary_pair(m))]
        for i in range(3):
            for j in range(3):
                pairs.append(("basis", {i:ONE},{Q-3+j:ONE}))
        rng=Random(20261204+m)
        for _ in range(8):
            v={0:ONE}
            w={Q-1:ONE}
            for i in range(1,17):
                v[i]=G(F(rng.randint(-2,2),16),F(rng.randint(-2,2),16))
                w[Q-1-i]=G(F(rng.randint(-2,2),16),F(rng.randint(-2,2),16))
            pairs.append(("sparse_random",v,w))
        receipts=[]
        for kind,v,w in pairs:
            candidate=propose(m,v,w)
            receipt=verify(m,v,w,candidate)
            if not receipt["accepted"]:
                raise AssertionError("exact witness replay failed")
            receipts.append({"kind":kind,"candidate":candidate,"receipt":receipt})
        pairings=[F(x["receipt"]["pairing_real"]) for x in receipts]
        minimum=min(pairings)
        rows.append({"m":m,"dimension":Q,"condition_upper":p["condition_upper"],
                     "previous_exponent":-uniform_reach(m)["uniform_mu_log2_lower"],
                     "algebraic_exponent":p["algebraic_phase_exponent"],
                     "rational_exponent":p["rational_phase_exponent"],
                     "minimum_sample_pairing":str(minimum),
                     "minimum_sample_log2":math.log2(minimum.numerator)-math.log2(minimum.denominator),
                     "witnesses":receipts})
    return {"schema":"isp11.v1","scope":"exact_sparse_vector_replay_on_public_finite_pairs",
            "roots":len(rows),"accepted_witnesses":sum(len(r["witnesses"]) for r in rows),
            "dense_matrices_allocated":0,"full_state_arrays_allocated":0,
            "trained_checkpoints":0,"rows":rows}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(20,20))
    start=time.monotonic()
    result=run()
    result["seconds"]=time.monotonic()-start
    result["peak_rss_mib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open("x") as f:
        json.dump(result,f,indent=2,allow_nan=False)
    print(json.dumps({"seconds":result["seconds"],"peak_rss_mib":result["peak_rss_mib"],
                     "accepted_witnesses":result["accepted_witnesses"],
                     "rows":[{k:v for k,v in row.items() if k!="witnesses"} for row in result["rows"]]},
                     indent=2))


if __name__=="__main__":
    main()
