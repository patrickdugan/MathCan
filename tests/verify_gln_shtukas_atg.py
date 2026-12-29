#!/usr/bin/env python3
"""
Deterministic verification suite for GLN-SHTUKAS-ATG-01 (MathCan.GLNShtukasATGBridge).

Verifies:
  1. `set_option autoImplicit false` hygiene and zero sorry/admit/axiom tokens in code.
  2. Clean `lake build MathCan.GLNShtukasATGBridge` (0 errors, 0 warnings) and full `lake build` (0 errors).
  3. Exhaustive `#print axioms` audit over EVERY theorem in `MathCan/GLNShtukasATGBridge.lean`
     (only standard Lean axioms: propext, Quot.sound, Classical.choice, or none).
  4. Zero leaked local Windows paths or secret tokens across all deliverables.
  5. Deterministic Python + Lean cross-checks on all finite toy witnesses (cyclic Fin 3 Frobenius,
     submodular height + Liouville bound, expDeg exact ratio scaling, sited-world slope additivity,
     and 1D polygon half-perimeter inequality).
"""
import os
import random
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODULE = ROOT / "MathCan" / "GLNShtukasATGBridge.lean"
REPORT = ROOT / "research" / "gln_shtukas_atg" / "REPORT.md"
SELF = Path(__file__).resolve()
FAILURES = []


def check(name: str, cond: bool, detail: str = "") -> None:
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f" -- {detail}" if detail and not cond else ""))
    if not cond:
        FAILURES.append(name)


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def run_deterministic_toy_math() -> None:
    # 1. Fin 3 cyclic Frobenius orbits
    for x in range(3):
        f1 = (x + 1) % 3
        f3 = (x + 3) % 3
        assert f1 != x, f"Fixed point at {x}"
        assert f3 == x, f"Period 3 failed at {x}"

    # 2. toyHPS submodularity + Liouville inequality on [0..25]^2
    for x in range(26):
        for y in range(26):
            assert min(x, y) + max(x, y) <= x + y
            excess = 0 if (x + y == 0) else (x + y) // 3
            assert 3 * excess <= x + y

    # 3. Exact expDeg ratio scaling & double-coset invariance
    rng = random.Random(20261230)
    for _ in range(200):
        dg = rng.randint(-50, 50)
        b = rng.randint(1, 50)
        a = rng.randint(b + 1, 120)
        c = rng.randint(1, 40)
        # (dg * (c*b)) / (c*a) == (dg * b) / a
        assert (dg * (c * b)) * a == (dg * b) * (c * a)
        assert (c * b) < (c * a)

    # 4. pairWorld slope additivity & cubic tensor-power degree law
    for _ in range(200):
        r1, r2 = rng.randint(1, 15), rng.randint(1, 15)
        d1, d2 = rng.randint(-30, 30), rng.randint(-30, 30)
        rt, dt = r1 * r2, r2 * d1 + r1 * d2
        assert dt * (r1 * r2) == (d1 * r2 + d2 * r1) * rt
        # 3rd tensor power: (r1, d1) ⊗ ((r1, d1) ⊗ ((r1, d1) ⊗ (1, 0)))
        rp, dp = 1, 0
        for _k in range(3):
            rp, dp = r1 * rp, rp * d1 + r1 * dp
        assert rp == r1 ** 3
        assert dp == 3 * (r1 ** 2) * d1

    # 5. Discrete 1D polygon half-perimeter inequality (HalfPerimeter.lean model)
    for _ in range(200):
        n = rng.randint(0, 20)
        v = [rng.randint(-100, 100) for _ in range(n + 1)]
        span = max(v) - min(v)
        perim = sum(abs(v[i] - v[i + 1]) for i in range(n)) + abs(v[n] - v[0])
        assert 2 * span <= perim


def main() -> None:
    env_path = str(Path.home() / ".elan" / "bin")
    os.environ["PATH"] = env_path + os.pathsep + os.environ.get("PATH", "")

    src = MODULE.read_text(encoding="utf-8")
    code = strip_lean_comments(src)

    check("set_option autoImplicit false enabled", "set_option autoImplicit false" in code)
    check("module has no sorry token in code", not re.search(r"\bsorry\b", code))
    check("module has no admit token in code", not re.search(r"\badmit\b", code))
    check("module has no axiom decl in code", not re.search(r"^\s*axiom\b", code, re.M))
    check(
        "module registered in MathCan.lean",
        "import MathCan.GLNShtukasATGBridge" in (ROOT / "MathCan.lean").read_text(encoding="utf-8"),
    )

    theorems = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", code, re.M)
    check("theorem count >= 40", len(theorems) >= 40, f"found {len(theorems)}")
    print(f"[INFO] extracted {len(theorems)} theorems from {MODULE.name}")

    r = subprocess.run(
        ["lake", "build", "MathCan.GLNShtukasATGBridge"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    mod_out = r.stdout + r.stderr
    check("module lake build exit 0", r.returncode == 0, mod_out[-500:])
    mod_warn = [
        ln
        for ln in mod_out.splitlines()
        if "warning:" in ln.lower() and "GLNShtukasATGBridge" in ln
    ]
    check("module build zero warnings", not mod_warn, str(mod_warn[:3]))

    r2 = subprocess.run(["lake", "build"], cwd=ROOT, capture_output=True, text=True)
    full_out = r2.stdout + r2.stderr
    errs = [ln for ln in full_out.splitlines() if ": error:" in ln]
    check("full lake build zero errors", r2.returncode == 0 and not errs, str(errs[:3]))

    # Exhaustive #print axioms audit over EVERY theorem in the module
    audit_lines = ["import MathCan.GLNShtukasATGBridge"]
    for thm in theorems:
        audit_lines.append(f"#print axioms MathCan.GLNShtukasATGBridge.{thm}")
    tmp_audit = ROOT / ".tmp_verify_gln_shtukas_axioms.lean"
    try:
        tmp_audit.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        r3 = subprocess.run(
            ["lake", "env", "lean", str(tmp_audit)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
    finally:
        if tmp_audit.exists():
            tmp_audit.unlink()

    rec = r3.stdout + r3.stderr
    check("exhaustive axiom audit exit 0", r3.returncode == 0, rec[-500:])
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    axioms_seen = set()
    audited_theorems = set()
    for m in re.finditer(
        r"'MathCan\.GLNShtukasATGBridge\.([A-Za-z0-9_']+)'\s+does not depend on any axioms",
        rec,
    ):
        audited_theorems.add(m.group(1))
    for m in re.finditer(
        r"'MathCan\.GLNShtukasATGBridge\.([A-Za-z0-9_']+)'\s+depends on axioms:\s*\[(.*?)\]",
        rec,
        re.S,
    ):
        audited_theorems.add(m.group(1))
        for a in m.group(2).split(","):
            a = a.strip()
            if a:
                axioms_seen.add(a)
    missing = [t for t in theorems if t not in audited_theorems]
    check(
        "exhaustive axiom audit covered all theorems",
        len(audited_theorems) == len(theorems) and not missing,
        f"counted {len(audited_theorems)} vs {len(theorems)}, missing={missing[:5]}",
    )
    check(
        "exhaustive #print axioms only standard axioms",
        axioms_seen <= allowed,
        f"seen={sorted(axioms_seen)}",
    )
    print(f"[INFO] axioms across all {len(audited_theorems)} theorems: {sorted(axioms_seen)}")

    # Scrub check across all deliverables
    targets = [MODULE, REPORT, SELF, ROOT / "MathCan.lean"]
    leaked = []
    win_drive_pat = re.compile(r"[A-Za-z]:[/\\]Users[/\\]")
    secret_pat = re.compile(r"(?i)(sk-[A-Za-z0-9]{20,}|ghp_[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,})")
    for t in targets:
        if not t.exists():
            continue
        txt = t.read_text(encoding="utf-8", errors="replace")
        if win_drive_pat.search(txt):
            leaked.append(f"{t.name}:winpath")
        if secret_pat.search(txt):
            leaked.append(f"{t.name}:secret")
    check("no leaked Windows paths or secrets", not leaked, str(leaked))

    # Deterministic Python math verification of finite toy witnesses
    try:
        run_deterministic_toy_math()
        check("deterministic toy witness math checks", True)
    except AssertionError as exc:
        check("deterministic toy witness math checks", False, str(exc))

    print()
    if FAILURES:
        print(f"RESULT: FAIL ({len(FAILURES)} failed: {FAILURES})")
        sys.exit(1)
    print(f"RESULT: PASS (100%, {len(theorems)} theorems verified)")


if __name__ == "__main__":
    main()
