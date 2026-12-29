#!/usr/bin/env python3
"""
Deterministic verification for GLN-SHTUKAS-ATG-01 (MathCan.GLNShtukasATGBridge).
"""
import re
import subprocess
import sys
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODULE = ROOT / "MathCan" / "GLNShtukasATGBridge.lean"
FAILURES = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f" -- {detail}" if detail and not cond else ""))
    if not cond:
        FAILURES.append(name)


def main():
    env_path = str(Path.home() / ".elan" / "bin")
    os.environ["PATH"] = env_path + os.pathsep + os.environ.get("PATH", "")

    r = subprocess.run(["lake", "build", "MathCan.GLNShtukasATGBridge"],
                       cwd=ROOT, capture_output=True, text=True)
    mod_out = r.stdout + r.stderr
    check("module lake build exit 0", r.returncode == 0, mod_out[-400:])
    mod_warn = [ln for ln in mod_out.splitlines() if "warning" in ln.lower()
                and "GLNShtukasATGBridge" in ln]
    check("module build zero warnings", not mod_warn, str(mod_warn[:3]))

    r2 = subprocess.run(["lake", "build"], cwd=ROOT, capture_output=True, text=True)
    full_out = r2.stdout + r2.stderr
    errs = [ln for ln in full_out.splitlines() if ": error:" in ln]
    check("full lake build zero errors", r2.returncode == 0 and not errs, str(errs[:3]))

    src = MODULE.read_text(encoding="utf-8")
    check("module has no sorry", not re.search(r"^\s*sorry\b", src, re.M))
    check("module has no admit tactic", not re.search(r"^\s*admit\b", src, re.M))
    check("module has no axiom decl", not re.search(r"^\s*axiom\b", src, re.M))
    check("module registered in MathCan.lean",
          "import MathCan.GLNShtukasATGBridge" in (ROOT / "MathCan.lean").read_text(encoding="utf-8"))

    r3 = subprocess.run(["lake", "env", "lean", str(MODULE)], cwd=ROOT,
                        capture_output=True, text=True)
    rec = r3.stdout + r3.stderr
    axioms_seen = set()
    for m in re.finditer(r"depends on axioms: \[(.*?)\]", rec):
        for a in m.group(1).replace("[", "").replace("]", "").split(","):
            a = a.strip()
            if a:
                axioms_seen.add(a)
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    check("#print axioms only standard axioms", axioms_seen <= allowed, str(axioms_seen))
    check("receipts present", "does not depend on any axioms" in rec or bool(axioms_seen))

    targets = [MODULE, ROOT / "research/gln_shtukas_atg/REPORT.md", ROOT / "MathCan.lean"]
    leaked = []
    secret_pat = re.compile(r"(?i)(sk-[A-Za-z0-9]{20,}|ghp_[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,})")
    for t in targets:
        if not t.exists():
            continue
        txt = t.read_text(encoding="utf-8", errors="replace")
        if ("C:" + chr(92) + "Users" + chr(92)) in txt or ("C:/Users/" in txt):
            leaked.append(str(t))
        if secret_pat.search(txt):
            leaked.append(str(t) + ":secret")
    check("no leaked Windows paths or secrets", not leaked, str(leaked))

    toy = (
        "import MathCan.GLNShtukasATGBridge\n"
        "theorem dummy_toy_check : MathCan.GLNShtukasATGBridge.LangCountLawAbs MathCan.GLNShtukasATGBridge.ToyPlace MathCan.GLNShtukasATGBridge.toyFrob := "
        "MathCan.GLNShtukasATGBridge.toyLangCountLaw\n"
        "example : Not (MathCan.GLNShtukasATGBridge.LangCountLawAbs Nat id) := "
        "MathCan.GLNShtukasATGBridge.separation_langLaw\n"
        "#print axioms MathCan.GLNShtukasATGBridge.toyLangCountLaw\n"
    )
    tmp = ROOT / "scratch_verify_toy.lean"
    tmp.write_text(toy, encoding="utf-8")
    r4 = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=ROOT,
                        capture_output=True, text=True)
    tmp.unlink()
    out4 = r4.stdout + r4.stderr
    check("toy witness deterministic checks", r4.returncode == 0 and "error" not in out4,
          out4[-400:])

    print()
    if FAILURES:
        print(f"RESULT: FAIL ({len(FAILURES)} failed)")
        sys.exit(1)
    print("RESULT: PASS (100%)")


if __name__ == "__main__":
    main()
