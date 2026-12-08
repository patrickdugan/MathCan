"""Reproduce the archived-capture bridge parity and lattice diagnostics.
Download the six initial-run ZIPs identified in initial_native_results.json
as dyn27-root-0.zip through dyn27-root-5.zip, then pass their directory.
No model checkpoint or earlier trajectory recomputation is needed.
"""
import argparse
import hashlib
import io
import json
import time
import zipfile
from pathlib import Path
import numpy as np
from fast_bridge import bridge_arrays,discrete_arrays

FIELDS=("operand_radius_grid","left_movable_coordinates","right_movable_coordinates",
        "rounded_movable_coordinates","outside_native_center_coordinates",
        "maximum_native_excess_grid","maximum_rounded_span_grid_ceil")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("archive_dir",type=Path)
    args=ap.parse_args()
    manifest=json.loads(Path(__file__).with_name("initial_native_results.json").read_text())
    expected=json.loads(Path(__file__).with_name("archive_replay_compact.json").read_text())
    rows=[]
    for item,control in zip(manifest["roots"],expected["rows"],strict=True):
        idx=item["root"];path=args.archive_dir/f"dyn27-root-{idx}.zip"
        assert hashlib.sha256(path.read_bytes()).hexdigest()==item["artifact_sha256"]
        with zipfile.ZipFile(path) as z:
            raw=z.read("producer.json")
            assert hashlib.sha256(raw).hexdigest()==item["data"]["producer_sha256"]
            p=json.loads(raw)
            capture=z.read("capture.npz")
            assert hashlib.sha256(capture).hexdigest()==p["archive_sha256"]
            with np.load(io.BytesIO(capture),allow_pickle=False) as a:
                h,l,x=(a[k] for k in ("left_operand","right_operand","x0"))
                t=time.monotonic();box,meta=bridge_arrays(h,l,x);seconds=time.monotonic()-t
                assert meta==p["bridge"]
                assert np.array_equal(box[0],a["input_lo"]) and np.array_equal(box[1],a["input_hi"])
                stats=discrete_arrays(h,l,x)
                compact=[[v[k] for k in FIELDS] for v in stats]
                assert compact==control["discrete"]
                rows.append({"root":p["root_id"],"artifact_sha256":item["artifact_sha256"],
                    "archive_sha256":p["archive_sha256"],"endpoint_metadata_parity":True,
                    "fast_seconds":seconds,"discrete":stats})
    print(json.dumps({"schema":"cert-dyn-27-archive-replay-v1","rows":rows},indent=2))

if __name__=="__main__":
    main()
