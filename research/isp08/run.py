"""Capped finite quantitative Reach/Split replay, using only the standard library."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import platform
import resource
import time
from fractions import Fraction as F
from pathlib import Path

from .quantitative import (
    paper_seed_margin,
    reach_certificate,
    source_family_margin,
    split_for_tolerance,
)


def serializable(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {key: serializable(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [serializable(item) for item in value]
    return value


def experiment() -> dict:
    rows = []
    for dimension in (3, 8, 16):
        for exponent in (2, 10, 40):
            weights = tuple(F(1, 2**exponent) if i % 4 == 1 else F(1, 2) for i in range(dimension - 1))
            seed = (F(1), *(F(0) for _ in range(dimension - 1)))
            receipt = reach_certificate(weights, seed)
            expected_radius = math.prod(weights)
            if receipt["unit_coefficient_target_inf_radius"] != expected_radius:
                raise AssertionError("weighted-shift exact radius disagrees with path product")
            rows.append({"dimension": dimension, "weak_exponent": exponent,
                         "exact_inf_target_radius": receipt["unit_coefficient_target_inf_radius"],
                         "exact_worst_unit_target_coefficient_cost": receipt["inverse_inf_norm"],
                         "determinant": receipt["determinant"], "inverse_replayed": True})
    general = reach_certificate((F(1, 2), F(1, 8)), (1, 1, -1))
    family = source_family_margin((F(1, 2), F(1, 8)), F(1), F(1))
    if family > general["unit_coefficient_target_inf_radius"]:
        raise AssertionError("uniform restricted-seed bound exceeds an exact member")
    paper = paper_seed_margin()
    r2 = paper["unit_coefficient_l2_target_radius_squared_lower"]
    paper["radius_log10_approx_for_display"] = (math.log10(r2.numerator) - math.log10(r2.denominator)) / 2
    splits = [split_for_tolerance(delta) for delta in (F(1), F(1, 2), F(1, 10))]
    checks = {"nine_exact_inverse_replays": len(rows) == 9,
              "fixed_seed_radius_matches_path_products": True,
              "general_seed_inverse_replayed": general["exact_inverse_replayed"],
              "restricted_seed_family_margin_positive": 0 < family <= general["unit_coefficient_target_inf_radius"],
              "paper_fixed_seed_margin_positive": r2 > 0,
              "all_split_thresholds_strict_and_minimal": all(
                  row["source_split_error_upper"] < row["requested_strict_tolerance"]
                  and row["previous_integer_fails_strict_target"] for row in splits),
              "unit_split_dimension_57630": splits[0]["dimension"] == 57630,
              "large_matrices_never_allocated": all(not row["large_matrix_allocated"] for row in splits)}
    if not all(checks.values()):
        raise AssertionError(checks)
    return serializable({"schema": "isp08.quantitative.v1", "evidence": "exact_finite_arithmetic_and_written_bounds",
                         "weights": "nonnegative rational contractions", "coefficient_budget_norm": "linfinity",
                         "shift_rows": rows, "general_seed": {key: value for key, value in general.items()
                                                                  if key not in ("krylov", "inverse")},
                         "restricted_seed_family_radius_lower": family, "paper_fixed_seed": paper,
                         "split_thresholds": splits, "checks": checks,
                         "paper_all_pairs_uniform_mu_computed": False, "neural_checkpoints_evaluated": 0})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists() and any(args.output.iterdir()):
        parser.error("output directory must be new or empty")
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (20, 20))
    started = time.monotonic()
    receipt = experiment()
    receipt["elapsed_seconds"] = time.monotonic() - started
    receipt["peak_rss_kib_linux"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    receipt["runtime"] = platform.python_version()
    receipt["resource_caps"] = {"address_space_bytes": 1024**3, "cpu_seconds": 20}
    receipt["source_sha256"] = {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                                 for path in sorted(Path(__file__).parent.glob("*.py"))}
    args.output.mkdir(parents=True, exist_ok=True)
    target = args.output / "summary.json"
    target.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    (args.output / "manifest.json").write_text(json.dumps({"summary.json": hashlib.sha256(target.read_bytes()).hexdigest()},
                                                       indent=2) + "\n")
    print(json.dumps({"passed": len(receipt["checks"]), "output": str(target)}, sort_keys=True))


if __name__ == "__main__":
    main()
