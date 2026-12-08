"""ALPOGE-41 source inventory and opt-in statement elaboration. Python 3.10+."""
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import tempfile
import unittest

# Public index: https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/
FAMILIES = {
    "analytic": "ExtendedRiemannHypothesis DedekindConjecture ArtinHolomorphy",
    "abc_szpiro": "AbcInequalityRationals AbcInequalityFields AbcInequalityRelative SzpiroConjecture SzpiroConjectureSharp HeightConjecture BogomolovMiyaokaYau",
    "approximation": "EffectiveRoth EffectiveRidout EffectiveSubspace",
    "mordell": "MordellPlaneCurves EffectiveMordell EffectiveMordellSharp SharpMordellConjecture EffectiveShafarevich ShafarevichVarieties EffectiveFaltings EffectiveFaltingsCosets UniformMordellCount UniformMordellCountSharp",
    "vojta": "VojtaConjecture BombieriLangConjecture BombieriLangHypersurface BombieriLangHeights UniformBombieriLang",
    "zilber_pink": "ZilberPinkConjecture ZilberPinkHeights",
    "corollaries": "LangSilvermanConjecture TorsionConjecture SerreUniformityQuestion ClassGroupsAndFields FourTermEquation FueterPolyaExplicit FueterPolyaConjecture PolynomialValues ErdosSzemeredi SkolemProblem SkolemPositivity",
}
REGISTRY = {n + ".lean": f for f, names in FAMILIES.items() for n in names.split()}
ARCHIVE_BYTES = 69913
SHA_PREFIX = "8320c39d8c43ba74"  # Published partial digest, NOT a full pin.


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inventory(blob, expected):
    if not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ValueError("require independently obtained full lowercase SHA-256")
    if len(blob) != ARCHIVE_BYTES or not expected.startswith(SHA_PREFIX) or sha(blob) != expected:
        raise ValueError("archive does not match registered December 7 snapshot")
    return read_members(blob)


def read_members(blob):
    files = {}
    with tarfile.open(fileobj=io.BytesIO(blob), mode="r:gz") as tf:
        for m in tf:
            p = PurePosixPath(m.name)
            if p.is_absolute() or ".." in p.parts:
                raise ValueError("unsafe archive path")
            if m.isdir():
                continue
            if not m.isfile() or p.name not in REGISTRY or p.name in files:
                raise ValueError("unexpected, duplicate, or nonregular member: " + m.name)
            if m.size > 2_000_000:
                raise ValueError("oversized member")
            data = tf.extractfile(m).read()
            data.decode("utf-8", errors="strict")
            files[p.name] = data
    if set(files) != set(REGISTRY):
        raise ValueError("archive filename set differs from registry")
    return files


def describe(files):
    return [{"file": n, "family": REGISTRY[n], "sha256": sha(b), "bytes": len(b),
             "split": "frontier_holdout", "semantic_status": "UNREVIEWED",
             "elaboration": "NOT_RUN", "proof_status": "NOT_SUPPLIED"}
            for n, b in sorted(files.items())]


def run(cmd, cwd, timeout):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=timeout, check=False)
    return {"returncode": p.returncode, "output": p.stdout}


def compile_reviewed(files, rows, workspace, expected_mathlib, timeout):
    # Only call in an isolated disposable environment AFTER manual source review.
    if not re.fullmatch(r"[0-9a-f]{40}", expected_mathlib or ""):
        raise ValueError("require full Mathlib commit SHA")
    root = workspace.resolve()
    ml = root / ".lake/packages/mathlib"
    rev = run(["git", "rev-parse", "HEAD"], ml, 20)
    dirty = run(["git", "status", "--porcelain"], ml, 20)
    if rev["returncode"] or rev["output"].strip() != expected_mathlib or dirty["returncode"] or dirty["output"].strip():
        raise ValueError("Mathlib checkout differs from pin or has local changes")
    version = run(["lake", "env", "lean", "--version"], root, 60)
    if version["returncode"]:
        raise ValueError("Lean environment unavailable")
    with tempfile.TemporaryDirectory(prefix="alpoge41-") as tmp:
        for row in rows:
            p = Path(tmp) / row["file"]
            p.write_bytes(files[row["file"]])
            try:
                result = run(["lake", "env", "lean", str(p)], root, timeout)
                row["elaboration"] = "PASS" if result["returncode"] == 0 else "FAIL"
                row["diagnostic_sha256"] = sha(result["output"].encode())
                row["returncode"] = result["returncode"]
            except subprocess.TimeoutExpired:
                row["elaboration"] = "TIMEOUT"
    return {"mathlib_commit": expected_mathlib, "lean_version": version["output"].strip(),
            "lake_manifest_sha256": sha((root / "lake-manifest.json").read_bytes()),
            "lean_toolchain_sha256": sha((root / "lean-toolchain").read_bytes())}


class Tests(unittest.TestCase):
    def tar(self, names):
        b = io.BytesIO()
        with tarfile.open(fileobj=b, mode="w:gz") as t:
            for name in names:
                data = b"import Mathlib\n"
                item = tarfile.TarInfo(name)
                item.size = len(data)
                t.addfile(item, io.BytesIO(data))
        return b.getvalue()

    def test_registry_and_inventory(self):
        self.assertEqual(len(REGISTRY), 41)
        rows = describe(read_members(self.tar(REGISTRY)))
        self.assertEqual(len(rows), 41)
        self.assertTrue(all(r["split"] == "frontier_holdout" for r in rows))
        self.assertTrue(all(r["proof_status"] == "NOT_SUPPLIED" for r in rows))

    def test_bad_members(self):
        for names in [list(REGISTRY)[:-1], list(REGISTRY) + [next(iter(REGISTRY))],
                      list(REGISTRY) + ["../bad.lean"], list(REGISTRY) + ["foreign.lean"]]:
            with self.subTest(names=names[-1]), self.assertRaises(ValueError):
                read_members(self.tar(names))

    def test_pin_fails_closed(self):
        for digest in [SHA_PREFIX, "0" * 64, SHA_PREFIX + "0" * 48]:
            with self.assertRaises(ValueError):
                inventory(b"untrusted", digest)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--archive", type=Path)
    p.add_argument("--sha256")
    p.add_argument("--out", type=Path)
    p.add_argument("--compile-reviewed", action="store_true")
    p.add_argument("--workspace", type=Path)
    p.add_argument("--mathlib-commit")
    p.add_argument("--timeout", type=int, default=180)
    a = p.parse_args()
    if a.self_test:
        return 0 if unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Tests)).wasSuccessful() else 1
    if not (a.archive and a.sha256 and a.out):
        p.error("--archive, --sha256 and --out required")
    if a.compile_reviewed and not (a.workspace and a.mathlib_commit):
        p.error("reviewed compilation requires --workspace and --mathlib-commit")
    files = inventory(a.archive.read_bytes(), a.sha256)
    rows = describe(files)
    receipt = {"schema": "alpoge41-v1", "archive_sha256": a.sha256,
               "archive_bytes": ARCHIVE_BYTES, "records": rows, "environment": None}
    if a.compile_reviewed:
        receipt["environment"] = compile_reviewed(files, rows, a.workspace, a.mathlib_commit, a.timeout)
    a.out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return int(a.compile_reviewed and any(r["elaboration"] != "PASS" for r in rows))


if __name__ == "__main__":
    raise SystemExit(main())
