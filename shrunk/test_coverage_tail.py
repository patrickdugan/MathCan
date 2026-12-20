"""Independent finite enumerations and numerical checks for coverage_tail."""

import unittest
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import ceil, comb
from unittest.mock import patch

import coverage_tail as ct


def _enumerate(B, k, t, m):
    """Count (largest occupancy, covered tuples in bin 0, total covered tuples)."""
    balls = list(product(range(B), product(range(t), repeat=k)))
    histogram = Counter()
    for sample in product(balls, repeat=m):
        occupancies = [0] * B
        seen = [[set() for _ in range(k)] for _ in range(B)]
        for b, mark in sample:
            occupancies[b] += 1
            for i, value in enumerate(mark):
                seen[b][i].add(value)
        covered = []
        for coords in seen:
            count = 1
            for values in coords:
                count *= len(values)
            covered.append(count)
        histogram[max(occupancies), covered[0], sum(covered)] += 1
    return histogram


def _decimal(q):
    return Decimal(q.numerator) / q.denominator


def _oracle(B, k, t, m, histogram, target):
    """Recompute every cap from an explicit distribution of outcomes."""
    total = sum(histogram.values())
    scores = []
    for s in range(1, m + 1):
        rows = [(y, z, n) for (r, y, z), n in histogram.items() if r <= s]
        if not rows:
            continue
        count = sum(n for _, _, n in rows)
        mean = Fraction(sum(y * n for y, _, n in rows), count)
        v = Fraction(sum(y * y * n for y, _, n in rows), count) - mean**2
        gap = Fraction(target, B) - mean
        upper = min(t, s) ** k - mean
        if max(z for _, z, _ in rows) < target:
            beta = Decimal(0)
        elif gap <= 0:
            beta = Decimal(1)
        else:
            beta = _decimal(-B * gap**2 / (2 * (v + upper * gap / 3))).exp()
        scores.append(((total - count + count * beta) / total, -s, beta))
    score, neg_s, beta = min(scores)
    return score, 1 - neg_s, beta


def _poisson_series(B, k, t, m):
    """Positive Poisson sum with a Markov chain for distinct coupon counts."""
    lam = Decimal(m) / B
    mass = (-lam).exp()
    dist = [Decimal(1)] + [Decimal(0)] * t
    mean = second = Decimal(0)
    for r in range(160):
        a = sum(p * j for j, p in enumerate(dist)) / t
        b = sum(p * j * j for j, p in enumerate(dist)) / (t * t)
        mean += mass * a**k
        second += mass * b**k
        mass *= lam / (r + 1)
        dist = [Decimal(0)] + [
            (dist[j] * j + dist[j - 1] * (t - j + 1)) / t for j in range(1, t + 1)
        ]
    return mean, (second - mean**2) / B


class CoverageTests(unittest.TestCase):
    def test_all_marked_assignments(self):
        cases = [
            (1, 2, 3, 3),
            (2, 2, 2, 4),
            (3, 1, 2, 4),
            (3, 3, 2, 3),
            (3, 2, 1, 5),
            (4, 2, 2, 2),
            (2, 1, 3, 3),
            (1, 1, 1, 1),
        ]
        with localcontext(prec=90):
            for B, k, t, m in cases:
                hist = _enumerate(B, k, t, m)
                n = sum(hist.values())
                scale = B * t**k
                self.assertEqual(n, scale**m)
                mean = Fraction(sum(z * w for (_, _, z), w in hist.items()), n * scale)
                var = (
                    Fraction(
                        sum(z * z * w for (_, _, z), w in hist.items()), n * scale**2
                    )
                    - mean**2
                )
                for eps, U in [(0, 1), (Fraction(1, 7), 2), ("0.5", 1), ("1.25", 3)]:
                    with self.subTest(args=(B, k, t, m, U, eps)):
                        result = ct.evaluate_tail(B, k, t, m, U, eps)
                        self.assertAlmostEqual(
                            result["expectation"], _decimal(mean), places=58
                        )
                        self.assertAlmostEqual(
                            result["variance"], _decimal(var), places=58
                        )
                        target = ceil((1 + Fraction(eps)) * mean * scale)
                        self.assertEqual(result["threshold_count"], target)
                        score, r0, beta = _oracle(B, k, t, m, hist, target)
                        self.assertEqual(result["r0"], r0)
                        self.assertAlmostEqual(
                            result["conditional_bound"], beta, places=58
                        )
                        self.assertAlmostEqual(
                            result["single_trial_bound"], score, places=58
                        )
                        self.assertGreaterEqual(result["tail_bound"], min(1, U * score))
                        self.assertAlmostEqual(
                            result["tail_bound"], min(1, U * score), places=58
                        )
                        hits = sum(w for (_, _, z), w in hist.items() if z >= target)
                        true_tail = 1 - Fraction(n - hits, n) ** U
                        self.assertGreaterEqual(
                            Fraction(result["tail_bound"]), true_tail
                        )
                        self.assertGreaterEqual(
                            Fraction(result["iid_tail_bound"]), true_tail
                        )
                        self.assertLessEqual(
                            result["iid_tail_bound"], result["tail_bound"]
                        )
                        self.assertAlmostEqual(
                            result["iid_tail_bound"], 1 - (1 - score) ** U, places=58
                        )
                        bad = sum(w for (r, _, _), w in hist.items() if r >= r0)
                        self.assertAlmostEqual(
                            result["occupancy_tail"], Decimal(bad) / n, places=58
                        )

    def test_every_conditional_moment(self):
        B, k, t, m = 3, 2, 2, 4
        hist = _enumerate(B, k, t, m)
        for cap in range(2, m + 1):
            good, moments = ct._conditional(B, k, t, m, cap, {})
            rows = [(y, n) for (r, y, _), n in hist.items() if r <= cap]
            self.assertEqual(good * t ** (k * m), moments.count)
            self.assertEqual(moments.count, sum(n for _, n in rows))
            self.assertEqual(moments.first, sum(y * n for y, n in rows))
            self.assertEqual(moments.second, sum(y * y * n for y, n in rows))

    def test_poisson_and_touchard(self):
        with localcontext(prec=100):
            for B, k, t, m in [(3, 3, 4, 2), (1, 2, 1, 4), (7, 1, 6, 2), (13, 5, 3, 7)]:
                mean, var = _poisson_series(B, k, t, m)
                result = ct.evaluate_tail(B, k, t, m, 1, "0.1", dps=75)
                self.assertAlmostEqual(result["poisson_expectation"], mean, places=73)
                self.assertAlmostEqual(result["poisson_variance"], var, places=73)
            x = Fraction(2, 3)
            tk = x + 3 * x**2 + x**3
            t2k = x + 31 * x**2 + 90 * x**3 + 65 * x**4 + 15 * x**5 + x**6
            r = ct.evaluate_tail(3, 3, 4, 2, 1, "0.1")
            self.assertAlmostEqual(r["touchard_upper"], _decimal(tk / 4**3), places=59)
            self.assertAlmostEqual(
                r["touchard_variance_upper"],
                _decimal((t2k - tk**2) / (3 * 4**6)),
                places=59,
            )

    def test_search_against_all_caps_and_moment_bounds(self):
        with localcontext(prec=90):
            for B, k, t, m in product((2, 7, 37), (1, 2, 5), (1, 3, 19), (5, 12)):
                with self.subTest(args=(B, k, t, m)):
                    r = ct.evaluate_tail(B, k, t, m, 4, "0.4")
                    self.assertLessEqual(r["expectation"], r["expectation_upper"])
                    self.assertLessEqual(r["expectation_upper"], r["touchard_upper"])
                    self.assertLessEqual(r["variance"], r["variance_upper"])
                    self.assertLessEqual(
                        r["variance_upper"], r["touchard_variance_upper"]
                    )
                    self.assertLessEqual(
                        r["poisson_variance"], r["touchard_variance_upper"]
                    )
                    self.assertLessEqual(r["poisson_expectation"], r["touchard_upper"])
                    candidates = []
                    for s in range(ceil(m / B), m + 1):
                        good, raw = ct._conditional(B, k, t, m, s, {})
                        cut = ct._cut(B, k, t, m, s, good, raw, r["threshold_count"])
                        candidates.append((ct._score(cut, B**m, True), -s))
                    self.assertEqual(r["r0"], 1 - min(candidates)[1])

    def test_threshold_equality_and_impossibility(self):
        exact = ct.evaluate_tail(2, 1, 2, 2, 1, Fraction(1, 7))
        above = ct.evaluate_tail(2, 1, 2, 2, 1, Fraction(1, 7) + Fraction(1, 10**100))
        self.assertEqual(exact["threshold_count"], 2)
        self.assertGreaterEqual(exact["tail_bound"], Decimal("0.75"))
        self.assertEqual(above["threshold_count"], 3)
        self.assertEqual(above["tail_bound"], 0)
        self.assertEqual(above["r0"], 3)

    def test_precision_and_large_scales(self):
        r = ct.evaluate_tail(10**24, 5, 10**16, 1, 10**30, "1e-40", dps=80)
        self.assertEqual(r["expectation"], Decimal("1e-104"))
        self.assertEqual(r["variance"], 0)
        self.assertEqual(r["tail_bound"], 0)
        self.assertGreater(r["poisson_variance"], 0)
        self.assertGreater(r["poisson_expectation"], r["expectation"])
        saturated = ct.evaluate_tail(1, 1, 1, 300, 3, 0.1)
        self.assertEqual(saturated["poisson_expectation"], 1)
        self.assertGreater(saturated["poisson_variance"], 0)
        self.assertEqual(saturated["tail_bound"], 0)

    def test_validation(self):
        for index, bad in enumerate((0, False, 1.0, -1, 0, "-0.01")):
            args = [2, 2, 2, 2, 2, 1]
            args[index] = bad
            with self.assertRaises(ValueError):
                ct.evaluate_tail(*args)
        for bad in ("NaN", "inf", None, "1/0"):
            with self.assertRaises(ValueError):
                ct.evaluate_tail(2, 2, 2, 2, 2, bad)


class FastCoverageTests(unittest.TestCase):
    def assert_certified(self, fast, exact):
        # The full higher-precision reference interval must fit inside
        # the certificate, including the clipped and independent transforms.
        for name in ("single_trial", "tail", "iid_tail"):
            lower = name + "_optimum_lower"
            upper = name + "_bound"
            self.assertLessEqual(fast[lower], exact[lower])
            self.assertGreaterEqual(fast[upper], exact[upper])
            self.assertGreaterEqual(
                Fraction(fast[name + "_gap_upper"]),
                Fraction(fast[upper]) - Fraction(exact[lower]),
            )
        self.assertLessEqual(exact["tail_bound"], fast["tail_optimum_upper"])
        self.assertLessEqual(
            Fraction(fast["tail_gap_lower"]),
            Fraction(fast["tail_bound"]) - Fraction(exact["tail_bound"]),
        )

    def test_forced_fast_against_exact(self):
        # Exercise the fast implementation even when auto would use exact.
        with localcontext(prec=100):
            for m, k, t, eps in product(
                (1, 2, 5, 8, 12), (1, 2, 4), (1, 2, 4, 11), (0, Fraction(1, 7), 1)
            ):
                for B in (m, m + 3, 23, 59, 2048):
                    args = B, k, t, m, 2, eps
                    with self.subTest(args=args):
                        exact = ct.evaluate_tail(*args, method="exact", dps=80)
                        fast = ct.evaluate_tail(*args, method="fast", dps=60)
                        self.assertEqual(fast["method"], "fast")
                        self.assert_certified(fast, exact)
                        self.assertLessEqual(fast["tail_gap_upper"], Decimal("1e-60"))
                        for key in ("threshold_count", "threshold_count_upper", "r0"):
                            self.assertEqual(fast[key], exact[key], key)
                        for key in (
                            "expectation",
                            "variance",
                            "variance_upper",
                            "poisson_expectation",
                            "poisson_variance",
                            "touchard_upper",
                            "occupancy_tail",
                            "conditional_bound",
                            "single_trial_bound",
                            "tail_bound",
                            "iid_tail_bound",
                        ):
                            self.assertLessEqual(
                                abs(fast[key] - exact[key]),
                                abs(exact[key]) * Decimal("1e-58"),
                                key,
                            )
                        for key in (
                            "occupancy_tail",
                            "conditional_bound",
                            "single_trial_bound",
                            "tail_bound",
                            "iid_tail_bound",
                        ):
                            self.assertGreaterEqual(
                                fast[key] + Decimal("1e-78"), exact[key], key
                            )

    def test_incomplete_inclusion_exclusion_is_conservative(self):
        # Deliberately stop after very few intersections and excess counts.
        for B, k, t, m in [(20, 3, 5, 20), (70, 2, 3, 40), (130, 6, 40, 100)]:
            raw, *_ = ct._fast_moments(B, k, t, m, Fraction(1, 5), 40)
            D = raw.D
            for s in range(1, 10):
                good, truth = ct._conditional(B, k, t, m, s, {})
                for depth, excess in [(1, 2), (3, 4), (12, 32)]:
                    lost, b, lost_lo, b_lo = ct._small_cap(
                        B, k, t, m, s, raw, depth, excess
                    )
                    self.assertLessEqual(lost_lo * B**m, (B**m - good) * D)
                    self.assertLessEqual(b_lo.mean * truth.count, truth.first * D)
                    self.assertLessEqual(
                        b_lo.variance * truth.count**2, truth.variance_numerator * D**2
                    )
                    self.assertGreaterEqual(lost * B**m, (B**m - good) * D)
                    self.assertGreaterEqual(b.mean * truth.count, truth.first * D)
                    self.assertGreaterEqual(
                        b.variance * truth.count**2, truth.variance_numerator * D**2
                    )

    def test_certificate_against_unpruned_scan(self):
        # Include low precision to move the large-cap boundary into a
        # range in which every capped distribution can be counted.
        with localcontext(prec=110):
            for B, k, t, m in [
                (67, 2, 3, 65),
                (96, 3, 100, 72),
                (120, 5, 9, 80),
                (400, 2, 200, 68),
            ]:
                for eps, U in [(0, 1), ("0.15", 3), (5, 2)]:
                    args = B, k, t, m, U, eps
                    fast = ct.evaluate_tail(*args, method="fast", dps=8)
                    with patch.object(ct, "_can_stop", return_value=False):
                        exact = ct.evaluate_tail(*args, method="exact", dps=90)
                    self.assert_certified(fast, exact)
                    values = []
                    for s in range(1, m + 1):
                        good, y = ct._conditional(B, k, t, m, s, {})
                        cut = ct._cut(B, k, t, m, s, good, y, exact["threshold_count"])
                        values.append(ct._score(cut, B**m, False))
                    self.assertLessEqual(
                        fast["single_trial_optimum_lower"], min(values)
                    )
                    self.assertGreaterEqual(fast["single_trial_bound"], min(values))

    def test_nonzero_gap_and_clipping(self):
        args = 10**12, 4, 1000, 10**11
        with patch.object(ct, "_optimize", side_effect=AssertionError):
            result = ct.evaluate_tail(*args, 2, "0.2")
            self.assertGreater(result["tail_gap_lower"], Decimal("4.9130e-244"))
            self.assertLess(result["tail_gap_upper"], Decimal("4.9131e-244"))
            partial = ct.evaluate_tail(*args, 823 * 10**240, "0.2")
            self.assertEqual(partial["tail_bound"], 1)
            self.assertGreater(partial["tail_gap_lower"], Decimal("0.201264"))
            self.assertLess(partial["tail_gap_upper"], Decimal("0.201266"))
            clipped = ct.evaluate_tail(*args, 10**245, "0.2")
            self.assertEqual(clipped["tail_optimum_lower"], 1)
            self.assertEqual(clipped["tail_gap_upper"], 0)

    def test_large_cap_overflow_bound(self):
        with localcontext(prec=50):
            for B, m in [(8, 8), (31, 24), (130, 100)]:
                for h in range(5, m + 1):
                    tail = Fraction(
                        sum(comb(m, i) * (B - 1) ** (m - i) for i in range(h, m + 1)),
                        B**m,
                    )
                    good = ct._capped_counts(B, m, h - 1)[m]
                    actual = 1 - Fraction(good, B**m)
                    dummy = ct._Choice(h - 1, Decimal(1), Decimal(0), Decimal(1))
                    self.assertLessEqual(Fraction(ct._bad_lower(B, m, h - 1)), actual)
                    self.assertGreaterEqual(
                        Fraction(ct._witness_upper(B, m, dummy)), actual
                    )
                    self.assertGreaterEqual(
                        Fraction(ct._bad(B, m, h - 1)), min(1, B * tail)
                    )

    def test_bisection_against_full_scan_of_large_cap_envelope(self):
        with localcontext(prec=60):
            for B, k, t, m, eps in [
                (10**9, 2, 800, 10**9, Fraction(1, 4)),
                (10**12, 4, 300, 10**11, Fraction(1, 5)),
            ]:
                raw, *_, target, _ = ct._fast_moments(B, k, t, m, eps, 40)
                start = 60
                lost = ceil(Fraction(ct._bad(B, m, start)) * raw.D)
                bounds = raw.restrict(raw.D - lost)

                scores = {}
                for s in range(start, t):
                    q = ct._bad(B, m, s)
                    trial = ct._choose(B, k, t, m, target, s, q, bounds)
                    scores[s] = q + trial.beta

                candidates = list(ct._far_caps(B, k, t, m, target, start, bounds))
                self.assertLess(len(candidates), 12)
                self.assertEqual(
                    min(scores[s] for s in candidates), min(scores.values())
                )

    def test_large_auto_does_not_use_counting_backend(self):
        with (
            patch.object(ct, "_capped_counts", side_effect=AssertionError),
            patch.object(ct, "_unconditional", side_effect=AssertionError),
        ):
            for args in [
                (10**6, 8, 256, 10**6, 4, "0.1"),
                (10**12, 4, 1000, 10**11, 2, "0.2"),
                (10**15, 2, 10**9, 10**15, 2, "0.25"),
            ]:
                result = ct.evaluate_tail(*args)
                self.assertEqual(result["method"], "fast")
                self.assertLessEqual(result["variance"], result["variance_upper"])
                self.assertLessEqual(result["expectation"], result["expectation_upper"])
                self.assertGreater(result["iid_tail_bound"], 0)
                self.assertLessEqual(result["iid_tail_bound"], result["tail_bound"])
                self.assertLess(result["tail_bound"], 1)
                self.assertGreater(result["r0"], 1)
                self.assertLess(result["r0"], args[3])

    def test_threshold_precision_and_dispatch(self):
        exact = ct.evaluate_tail(2, 1, 2, 2, 1, Fraction(1, 7), method="fast")
        above = ct.evaluate_tail(
            2, 1, 2, 2, 1, Fraction(1, 7) + Fraction(1, 10**200), method="fast"
        )
        self.assertEqual(exact["threshold_count"], 2)
        self.assertEqual(above["threshold_count"], 3)
        self.assertEqual(above["tail_bound"], 0)
        self.assertEqual(ct.evaluate_tail(2, 1, 3, 4, 1, 1)["method"], "exact")
        self.assertEqual(ct.evaluate_tail(2, 1, 3, 2, 1, 1)["method"], "exact")
        for mode in ("fast", "bad"):
            with self.assertRaises(ValueError):
                ct.evaluate_tail(2, 1, 3, 4, 1, 1, method=mode)
        args = (1000, 3, 30, 1000, 1, 1)
        exact = ct.evaluate_tail(*args, method="exact", dps=75)
        fast = ct.evaluate_tail(*args, method="fast", dps=75)
        self.assertEqual(fast["r0"], exact["r0"])
        self.assertEqual(fast["expectation"], exact["expectation"])
        self.assertEqual(fast["variance"], exact["variance"])
        self.assertAlmostEqual(
            fast["single_trial_bound"], exact["single_trial_bound"], places=70
        )

    def test_near_integer_and_underflow(self):
        # Place the threshold just above an integer, too close to separate
        # at low precision. The safe lower endpoint should move up on refinement.
        with localcontext(prec=250):
            B = 10**5
            mean = 1 - (1 - Decimal(1) / B) ** B
            eps = (64000 + Decimal("1e-180")) / (B * mean) - 1
            low = ct.evaluate_tail(B, 1, 1, B, 1, eps, dps=24)
            high = ct.evaluate_tail(B, 1, 1, B, 1, eps, dps=200)
            self.assertEqual(
                (low["threshold_count"], low["threshold_count_upper"]), (64000, 64001)
            )
            self.assertEqual(high["threshold_count"], 64001)
            self.assertGreaterEqual(low["tail_bound"], high["tail_bound"])
        # A possible event whose bound is below Decimal's smallest normal
        # value must still receive a strictly positive upper bound.
        tiny = ct.evaluate_tail(10**20, 2, 2, 10**20, 1, "0.5")
        self.assertGreater(tiny["tail_bound"], 0)


if __name__ == "__main__":
    unittest.main()
