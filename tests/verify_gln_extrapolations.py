"""Deterministic verification suite for Track 7: GLN pure-math extrapolations in MathCan.

Verifies:
1. Static Lean 4 hygiene across all 4 new Init-only modules (zero sorry, zero admit,
   zero custom axioms, zero Mathlib imports, MathCan.lean imports, zero leaked local paths).
2. Live `lake build` & `#print axioms` verification (only standard Lean axioms:
   propext, Classical.choice, Quot.sound, or none; zero sorryAx).
3. Exhaustive & deterministic seeded cross-checks of every mathematical witness
   and identity across GLNTensorSlopes, GLNCodesWeilBridge, GLNGatesAndSwaps,
   and GLNAsymptoticPreorder.
"""

from __future__ import annotations

import itertools
import os
import pathlib
import random
import re
import shutil
import subprocess
import unittest
from fractions import Fraction

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
MODULES = [
    "GLNTensorSlopes",
    "GLNCodesWeilBridge",
    "GLNGatesAndSwaps",
    "GLNAsymptoticPreorder",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SEED = 20261229


def _strip_lean_comments(src: str) -> str:
    """Remove block `/- ... -/` and line `-- ...` comments from Lean source."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif i + 1 < n and src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def _find_lake_exe() -> str | None:
    exe = shutil.which("lake")
    if exe:
        return exe
    candidate = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    if candidate.exists():
        return str(candidate)
    return None


class GLNLeanHygieneAndBuildTests(unittest.TestCase):
    def test_lean_files_exist_and_imported_in_mathcan(self) -> None:
        root_lean = (REPO_ROOT / "MathCan.lean").read_text(encoding="utf-8")
        for mod in MODULES:
            path = REPO_ROOT / "MathCan" / f"{mod}.lean"
            self.assertTrue(path.exists(), f"Missing module: {path}")
            self.assertRegex(
                root_lean,
                rf"(?m)^import\s+MathCan\.{mod}\b",
                f"MathCan.lean missing import MathCan.{mod}",
            )

    def test_zero_sorry_admit_custom_axiom_and_zero_mathlib(self) -> None:
        for mod in MODULES:
            path = REPO_ROOT / "MathCan" / f"{mod}.lean"
            raw = path.read_text(encoding="utf-8")
            code = _strip_lean_comments(raw)
            self.assertNotRegex(code, r"\bsorry\b", f"Found sorry in {mod}")
            self.assertNotRegex(code, r"\badmit\b", f"Found admit in {mod}")
            self.assertNotRegex(code, r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", f"Found axiom in {mod}")
            self.assertNotRegex(code, r"(?m)^import\s+Mathlib\b", f"Found Mathlib import in {mod}")
            self.assertRegex(code, r"(?m)^import\s+Init\b", f"Missing Init import in {mod}")

    def test_no_leaked_absolute_user_paths(self) -> None:
        pattern = re.compile(r"[A-Za-z]:[/\\]" + "Users" + r"[/\\]")
        files_to_check = [REPO_ROOT / "MathCan" / f"{m}.lean" for m in MODULES]
        files_to_check.append(REPO_ROOT / "tests" / "verify_gln_extrapolations.py")
        report_path = REPO_ROOT / "research" / "gln_extrapolations" / "REPORT.md"
        if report_path.exists():
            files_to_check.append(report_path)
        for path in files_to_check:
            txt = path.read_text(encoding="utf-8")
            self.assertIsNone(pattern.search(txt), f"Leaked absolute path in {path.name}")

    def test_live_lake_build_and_print_axioms(self) -> None:
        lake = _find_lake_exe()
        self.assertIsNotNone(lake, "lake executable not found on PATH or ~/.elan/bin")
        env = os.environ.copy()
        elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

        targets = [f"MathCan.{m}" for m in MODULES]
        proc = subprocess.run(
            [lake, "build", *targets],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = proc.stdout + "\n" + proc.stderr
        self.assertEqual(proc.returncode, 0, f"lake build failed:\n{combined}")
        self.assertNotIn("sorryAx", combined, f"Found sorryAx in build output:\n{combined}")

        expected_prints = 0
        for mod in MODULES:
            code = _strip_lean_comments((REPO_ROOT / "MathCan" / f"{mod}.lean").read_text(encoding="utf-8"))
            expected_prints += len(re.findall(r"(?m)^#print axioms\s+", code))

        verified_prints = 0
        dep_re = re.compile(
            r"'MathCan\.(GLNTensorSlopes|GLNCodesWeilBridge|GLNGatesAndSwaps|GLNAsymptoticPreorder)\.[^']+' "
            r"(?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)"
        )
        for match in dep_re.finditer(combined):
            verified_prints += 1
            ax_str = match.group(2)
            if ax_str is not None:
                axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
                self.assertTrue(
                    axioms.issubset(ALLOWED_AXIOMS),
                    f"Unexpected axioms {axioms} in {match.group(0)}",
                )
        self.assertEqual(
            verified_prints,
            expected_prints,
            f"Expected {expected_prints} #print axioms receipts, parsed {verified_prints}",
        )


class GLNTensorSlopesCrossCheckTests(unittest.TestCase):
    def test_fin_subworld_tensor_slopes_and_dist_identities(self) -> None:
        rng = random.Random(SEED)
        m, n = 3, 4

        def rk(mask: int, size: int) -> int:
            return sum((mask >> i) & 1 for i in range(size))

        def vol(base: list[int], shift: int, mask: int) -> int:
            return sum(base[i] + shift for i in range(len(base)) if (mask >> i) & 1)

        def dist_rk(x: int, y: int, size: int) -> int:
            return 2 * rk(x | y, size) - rk(x, size) - rk(y, size)

        for _ in range(100):
            base_d = [rng.randint(-5, 5) for _ in range(m)]
            shift_d = rng.randint(-3, 3)
            base_e = [rng.randint(-5, 5) for _ in range(n)]
            shift_e = rng.randint(-3, 3)

            # Pick X' ⊆ X in Fin m and Y' ⊆ Y in Fin n
            x_sub = rng.randint(0, (1 << m) - 1)
            x_sup = x_sub | rng.randint(0, (1 << m) - 1)
            y_sub = rng.randint(0, (1 << n) - 1)
            y_sup = y_sub | rng.randint(0, (1 << n) - 1)
            anchor = rng.randint(0, (1 << m) - 1)

            # distRk symmetry, zero diagonal, triangle, and anchor submodularity
            self.assertEqual(dist_rk(x_sub, x_sup, m), dist_rk(x_sup, x_sub, m))
            self.assertEqual(dist_rk(x_sup, x_sup, m), 0)
            self.assertLessEqual(
                dist_rk(x_sub, anchor, m),
                dist_rk(x_sub, x_sup, m) + dist_rk(x_sup, anchor, m),
            )
            self.assertLessEqual(
                dist_rk(x_sub | x_sup, anchor, m) + dist_rk(x_sub & x_sup, anchor, m),
                dist_rk(x_sub, anchor, m) + dist_rk(x_sup, anchor, m),
            )

            # Exact maximal slopes on [X', X] and [Y', Y]
            a_slope = max(
                (Fraction(base_d[i] + shift_d, 1) for i in range(m) if ((x_sup >> i) & 1) and not ((x_sub >> i) & 1)),
                default=Fraction(0, 1),
            )
            b_slope = max(
                (Fraction(base_e[j] + shift_e, 1) for j in range(n) if ((y_sup >> j) & 1) and not ((y_sub >> j) & 1)),
                default=Fraction(0, 1),
            )

            # Tensor product masks on Fin (m * n)
            def tens(u: int, v: int) -> int:
                res = 0
                for i in range(m):
                    for j in range(n):
                        if ((u >> i) & 1) and ((v >> j) & 1):
                            res |= 1 << (i * n + j)
                return res

            tens_base = [base_d[i] + base_e[j] for i in range(m) for j in range(n)]
            tens_shift = shift_d + shift_e

            xy = tens(x_sup, y_sup)
            w0 = tens(x_sub, y_sup) | tens(x_sup, y_sub)

            # Exact rank & degree gap factorizations
            self.assertEqual(
                rk(xy, m * n) - rk(w0, m * n),
                (rk(x_sup, m) - rk(x_sub, m)) * (rk(y_sup, n) - rk(y_sub, n)),
            )
            self.assertEqual(
                vol(tens_base, tens_shift, xy) - vol(tens_base, tens_shift, w0),
                (rk(y_sup, n) - rk(y_sub, n)) * (vol(base_d, shift_d, x_sup) - vol(base_d, shift_d, x_sub))
                + (rk(x_sup, m) - rk(x_sub, m)) * (vol(base_e, shift_e, y_sup) - vol(base_e, shift_e, y_sub)),
            )

            # Check unconditional fin_slopes_tens_add on sampled intermediate subobjects Z
            diff_bits = [k for k in range(m * n) if ((xy >> k) & 1) and not ((w0 >> k) & 1)]
            ab = a_slope + b_slope
            for _sample in range(8):
                z = w0
                for bit in diff_bits:
                    if rng.choice([True, False]):
                        z |= 1 << bit
                lhs = (vol(tens_base, tens_shift, z) - vol(tens_base, tens_shift, w0)) * ab.denominator
                rhs = ab.numerator * (rk(z, m * n) - rk(w0, m * n))
                self.assertLessEqual(lhs, rhs)

    def test_cyclic_shift3_packing(self) -> None:
        img = [(i + 1) % 3 for i in range(3)]
        self.assertEqual(sorted(img), [0, 1, 2])


class GLNCodesWeilBridgeCrossCheckTests(unittest.TestCase):
    def test_critical_line_symmetry_collapse(self) -> None:
        for den in range(1, 25):
            for num in range(-2 * den, 3 * den + 1):
                if 2 * num <= den and 2 * (den - num) <= den:
                    self.assertEqual(2 * num, den)

    def test_lagrange_cauchy_schwarz_and_sqrt_cancellation(self) -> None:
        rng = random.Random(SEED + 1)
        for _ in range(200):
            length = rng.randint(1, 12)
            a = [rng.randint(-10, 10) for _ in range(length)]
            b = [rng.randint(-10, 10) for _ in range(length)]
            dot = sum(x * y for x, y in zip(a, b))
            sa = sum(x * x for x in a)
            sb = sum(y * y for y in b)
            lagrange = sum(
                (a[i] * b[j] - a[j] * b[i]) ** 2
                for i in range(length)
                for j in range(i + 1, length)
            )
            self.assertEqual(sa * sb - dot * dot, lagrange)
            self.assertLessEqual(dot * dot, sa * sb)
            self.assertLessEqual(sum(a) ** 2, length * sa)

    def test_gauss_int_orthogonality_and_parseval_Z4(self) -> None:
        rng = random.Random(SEED + 2)
        imag_pows = [complex(1, 0), complex(0, 1), complex(-1, 0), complex(0, -1)]
        for k in range(16):
            s = sum(imag_pows[(k * x) % 4] for x in range(4))
            expected = complex(4, 0) if k % 4 == 0 else complex(0, 0)
            self.assertEqual(s, expected)
        for _ in range(100):
            f = [rng.randint(-15, 15) for _ in range(4)]
            f_hat = [sum(f[x] * imag_pows[(k * x) % 4] for x in range(4)) for k in range(4)]
            lhs = sum(int(v.real) ** 2 + int(v.imag) ** 2 for v in f_hat)
            rhs = 4 * sum(x * x for x in f)
            self.assertEqual(lhs, rhs)

    def test_discrete_weil_positivity_and_correlation_bound(self) -> None:
        rng = random.Random(SEED + 3)
        for n in range(1, 10):
            for _ in range(15):
                psi = [rng.randint(-8, 8) for _ in range(n)]
                quad = [sum(psi[x] * psi[(x + g) % n] for x in range(n)) for g in range(n)]
                self.assertEqual(quad[0], sum(x * x for x in psi))
                self.assertEqual(sum(quad), sum(psi) ** 2)
                self.assertGreaterEqual(sum(quad), 0)
                for g in range(n):
                    self.assertLessEqual(quad[g] ** 2, quad[0] ** 2)


class GLNGatesAndSwapsCrossCheckTests(unittest.TestCase):
    def test_fin4_gates_involution_commutation_conjugation(self) -> None:
        states = list(itertools.product([False, True], repeat=4))

        def cnot4(x: tuple[bool, ...]) -> tuple[bool, ...]:
            return (x[0], x[0] ^ x[1], x[2], x[3])

        def toffoli4(x: tuple[bool, ...]) -> tuple[bool, ...]:
            return (x[0], x[1], (x[0] and x[1]) ^ x[2], x[3])

        def swap23(x: tuple[bool, ...]) -> tuple[bool, ...]:
            return (x[0], x[1], x[3], x[2])

        def swap12(x: tuple[bool, ...]) -> tuple[bool, ...]:
            return (x[0], x[2], x[1], x[3])

        def is_gate(support: set[int], fn) -> bool:
            for x in states:
                fx = fn(x)
                for b in range(4):
                    if b not in support and fx[b] != x[b]:
                        return False
                for y in states:
                    if all(x[b] == y[b] for b in support):
                        fy = fn(y)
                        if any(fx[b] != fy[b] for b in support):
                            return False
            return True

        self.assertTrue(is_gate({0, 1}, cnot4))
        self.assertTrue(is_gate({0, 1, 2}, toffoli4))
        self.assertTrue(is_gate({2, 3}, swap23))
        for x in states:
            self.assertEqual(cnot4(cnot4(x)), x)
            self.assertEqual(toffoli4(toffoli4(x)), x)
            self.assertEqual(swap23(swap23(x)), x)
            self.assertEqual(cnot4(swap23(x)), swap23(cnot4(x)))

        conj = lambda x: swap12(cnot4(swap12(x)))
        self.assertTrue(is_gate({0, 2}, conj))

    def test_swap_decomposition_all_S4_permutations(self) -> None:
        for perm in itertools.permutations(range(4)):
            # Constructive exists_swaps algorithm on list [0, 1, 2, 3]
            h = list(range(4))
            swaps_used = []
            for a in range(4):
                if h[a] != perm[a]:
                    s, t = h[a], perm[a]
                    self.assertNotEqual(perm[s], s)
                    self.assertNotEqual(perm[t], t)
                    swaps_used.append((s, t))
                    h = [t if v == s else (s if v == t else v) for v in h]
            self.assertEqual(tuple(h), perm)


class GLNAsymptoticPreorderCrossCheckTests(unittest.TestCase):
    def test_spectral_separation_and_wire_path(self) -> None:
        # Spectral separation witness: (3, 1) vs (2, 5) with unit (1, 1)
        # Under sublinear slack k(n) = floor(sqrt(n)), 3n > 2n + k(n) for all n >= 2
        for n in range(2, 60):
            k_n = int(n**0.5)
            self.assertGreater(3 * n, 2 * n + k_n)

        # Fin 3 wire-routing triangle inequality and multi-hop path bound
        def wire(p: int, q: int) -> int:
            return abs(p - q)

        for p, q, r in itertools.product(range(3), repeat=3):
            self.assertLessEqual(wire(p, r), wire(p, q) + wire(q, r))
        for p, q1, q2, r in itertools.product(range(3), repeat=4):
            self.assertLessEqual(wire(p, r), wire(p, q1) + wire(q1, q2) + wire(q2, r))

    def test_height_ring_kron_mass_and_dot_bound(self) -> None:
        rng = random.Random(SEED + 4)

        def total_mass(xs: list[int]) -> int:
            return sum(abs(x) for x in xs)

        def kron(xs: list[int], ys: list[int]) -> list[int]:
            return [x * y for x in xs for y in ys]

        # Exact concrete witness from intHeightRing_dot_witness
        mu, nu = [2, -3], [-1, 4]
        self.assertEqual(total_mass(mu), 5)
        self.assertEqual(total_mass(nu), 5)
        prod = kron(mu, nu)
        self.assertEqual(len(prod), 4)
        for mask in range(1 << 4):
            filtered = [prod[i] for i in range(4) if (mask >> i) & 1]
            self.assertLessEqual(abs(sum(filtered)), 25)

        # Randomized mass_mul, mass_pow, and dot_bound checks
        for _ in range(100):
            xs = [rng.randint(-6, 6) for _ in range(rng.randint(1, 4))]
            ys = [rng.randint(-6, 6) for _ in range(rng.randint(1, 4))]
            b1, b2 = total_mass(xs), total_mass(ys)
            xy = kron(xs, ys)
            self.assertLessEqual(total_mass(xy), b1 * b2)
            # Power n = 2
            x2 = kron(xs, xs)
            self.assertLessEqual(total_mass(x2), b1 * b1)
            # Filtered contraction dot_bound
            subset = [v for v in xy if rng.choice([True, False])]
            self.assertLessEqual(abs(sum(subset)), b1 * b2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
