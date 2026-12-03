"""Check ISP-08 against the repository's pinned Lean and audit every theorem."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "MathCan" / "ISPQuantitativeReach.lean"
THEOREMS = (
    "diagonal_reaches_every_target", "diagonal_coefficients_unique", "missing_product_blocks_unit_target",
    "weak_bridge_unit_recovery", "weak_bridge_budget_2047_fails", "threshold_sufficient", "threshold_minimal",
    "dimension_formula", "strict_unit_error_threshold", "unit_error_dimension", "half_error_dimension",
)


def check(lean: str = "lean") -> dict:
    pin = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]
    version = subprocess.run([lean, "--version"], capture_output=True, text=True, check=True, timeout=15).stdout.strip()
    if f"version {pin}," not in version:
        raise RuntimeError(f"expected repository pin {pin}; observed {version}")
    text = SOURCE.read_text()
    declared = tuple(re.findall(r"^theorem\s+(\w+)", text, re.MULTILINE))
    if set(declared) != set(THEOREMS):
        raise RuntimeError("theorem audit list is incomplete or stale")
    result = subprocess.run([lean, "--memory=512", "--threads=1", str(SOURCE)], cwd=ROOT,
                            capture_output=True, text=True, timeout=60, check=False)
    log = result.stdout + result.stderr
    if result.returncode or "sorryAx" in log or "warning:" in log or "error:" in log:
        raise RuntimeError(f"Lean verification failed:\n{log}")
    reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.DOTALL))
    free = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms = {}
    for theorem in THEOREMS:
        name = "MathCan.ISPQuantitativeReach." + theorem
        if name not in reports and name not in free:
            raise RuntimeError(f"missing axiom report for {name}")
        dependencies = sorted(value.strip() for value in reports.get(name, "").split(",") if value.strip())
        if not set(dependencies) <= allowed:
            raise RuntimeError(f"unexpected axioms: {name}: {dependencies}")
        axioms[name] = dependencies
    return {"status": "kernel_checked", "version": version, "pin": pin, "theorems": len(THEOREMS),
            "limits": {"lean_memory_megabytes": 512, "threads": 1, "wall_seconds": 60},
            "axioms": axioms, "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    receipt = check(args.lean)
    encoded = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x") as handle:
            handle.write(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
