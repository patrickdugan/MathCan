"""Replay the exact extremal family and strengthened ISP-11 witness margins."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import resource
import time

from .sharp import constants, verify_constants, sharp_receipt, improved_parameters
from research.isp11.run import run as replay_previous


def serializable(x):
    if isinstance(x,F):
        return str(x)
    if isinstance(x,dict):
        return {k:serializable(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):
        return [serializable(v) for v in x]
    return x


def run():
    assert verify_constants()
    sharp=[sharp_receipt(F(1,2**b)) for b in (1,2,4,8,16,40,80,128)]
    previous=replay_previous()
    rows=[]
    count=0
    for row in previous["rows"]:
        p=improved_parameters(row["m"])
        lower=F(1,2**p["rational_exponent"])
        witnesses=row["witnesses"]
        accepted=sum(r["receipt"]["accepted"] and F(r["receipt"]["pairing_real"])>=lower for r in witnesses)
        if accepted!=len(witnesses):
            raise AssertionError("strengthened witness margin failed")
        count+=accepted
        rows.append({**p,"witnesses":witnesses,"accepted":accepted,
                     "minimum_sample_pairing":row["minimum_sample_pairing"]})
    return serializable({"schema":"isp12.sharp.v1","constants":constants(),
                         "general_sharpness_controls":sharp,"rows":rows,
                         "strengthened_witnesses":count,"dense_matrices_allocated":0,
                         "full_state_arrays_allocated":0,"analytic_scope":"written proof",
                         "checkpoint_evaluations":0})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(20,20))
    start=time.monotonic()
    result=run()
    result["elapsed_seconds"]=time.monotonic()-start
    result["peak_rss_mib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
    result["source_sha256"]={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in sorted(Path(__file__).parent.glob("*.py"))}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open("x") as handle:
        json.dump(result,handle,indent=2,allow_nan=False)
    print(json.dumps({"sharpness_controls":len(result["general_sharpness_controls"]),
                      "strengthened_witnesses":result["strengthened_witnesses"],
                      "rows":[{k:v for k,v in r.items() if k!="witnesses"} for r in result["rows"]],
                      "elapsed_seconds":result["elapsed_seconds"],
                      "peak_rss_mib":result["peak_rss_mib"]},indent=2))

if __name__=="__main__":
    main()
