import unittest
from fractions import Fraction as F
from itertools import product

from research.chitraverse.hodge_arbitrage import _solve_exact
from research.isp08.quantitative import (
    apply_shift,
    determinant_margin_squared,
    krylov,
    paper_seed_margin,
    prefixes,
    reach_certificate,
    solve_target,
    source_family_margin,
    split_family,
    split_for_tolerance,
)
from research.isp08.run import experiment


class QuantitativeReachTests(unittest.TestCase):
    def test_distinguished_seed_radius_is_exact_and_sharp(self):
        for weights in ((F(1, 2), F(1, 2)), (1, F(1, 1024)), (F(1, 7), F(1, 3), F(1, 11))):
            seed = (1,) + (0,) * len(weights)
            receipt = reach_certificate(weights, seed)
            self.assertEqual(receipt["unit_coefficient_target_inf_radius"], min(prefixes(weights)))
            self.assertEqual(receipt["inverse_inf_norm"], 1 / min(prefixes(weights)))

    def test_lower_solve_matches_existing_independent_gauss_jordan(self):
        weights = (F(1, 2), F(1, 8), F(1, 3))
        for tail in product((-1, 0, 1), repeat=3):
            seed = (1, *tail)
            k = krylov(weights, seed)
            target = (F(1, 3), -1, F(2, 3), 1)
            answer = solve_target(weights, seed, target, 10**9)
            self.assertEqual(answer["coefficients"], _solve_exact(k, target))

    def test_restricted_source_margin_bounds_whole_small_grid(self):
        weights = (F(1, 2), F(1, 4))
        lower = source_family_margin(weights, F(1, 2), 1)
        self.assertGreater(lower, 0)
        for head in (F(-2), F(-1, 2), F(1, 2), F(2)):
            for tail in product((-1, 0, 1), repeat=2):
                receipt = reach_certificate(weights, (head, *tail))
                self.assertLessEqual(lower, receipt["unit_coefficient_target_inf_radius"])

    def test_first_coordinate_hypothesis_and_missing_bridge_are_required(self):
        for weights, seed in (((1, 1), (0, 1, 1)), ((1, 0), (1, 0, 0))):
            with self.assertRaises(ValueError):
                reach_certificate(weights, seed)
        for eta, other in ((0, 1), (-1, 1), (1, -1)):
            with self.assertRaises(ValueError):
                source_family_margin((1, 1), eta, other)

    def test_coefficient_gate_and_exact_replay(self):
        small = solve_target((F(1, 2), F(1, 1024)), (1, 0, 0), (0, 0, 1), 2047)
        enough = solve_target((F(1, 2), F(1, 1024)), (1, 0, 0), (0, 0, 1), 2048)
        self.assertEqual(small["status"], "coefficient_limited")
        self.assertEqual(enough["status"], "reachable")
        self.assertEqual(enough["coefficients"], (0, 0, 2048))

    def test_norm_bound_on_diagonal_matrices(self):
        for values in product((F(1, 2), F(1), F(2)), repeat=3):
            determinant = values[0] * values[1] * values[2]
            f2 = sum(x*x for x in values)
            bound = determinant_margin_squared(3, determinant**2, f2)
            self.assertLessEqual(bound, min(values)**2)

    def test_split_multiplier_congruence_by_independent_truncated_multiplication(self):
        for m in range(1, 6):
            receipt = split_family(m)
            coefficients = [F(1), F(0), F(-1)]
            for _ in range(receipt["imaginary_pairs"]):
                coefficients = [coefficients[0], coefficients[1],
                                coefficients[2] + receipt["tau"]**2 * coefficients[0]]
            self.assertEqual(tuple(coefficients), receipt["low_product_coefficients"])
            self.assertEqual(receipt["source_split_error_upper"], F(48, m))

    def test_strict_split_tolerance_and_minimal_integer(self):
        for tolerance in (F(1), F(1, 2), F(1, 10), F(7, 3), F(100)):
            receipt = split_for_tolerance(tolerance)
            self.assertLess(receipt["source_split_error_upper"], tolerance)
            if receipt["m"] > 1:
                self.assertGreaterEqual(F(48, receipt["m"] - 1), tolerance)
        self.assertEqual(split_for_tolerance(1)["dimension"], 57630)
        self.assertEqual(split_for_tolerance(1)["dense_complex128_bytes"], 53139470400)

    def test_invalid_parameters(self):
        for m in (0, -1, True, 1.0, 1000001):
            with self.assertRaises(ValueError):
                split_family(m)
        for weights in ((-1, 1), (2, 1), (), (1,) * 64):
            with self.assertRaises(ValueError):
                prefixes(weights)
        with self.assertRaises(ValueError):
            apply_shift((1, 1), (1, 0))
        with self.assertRaises(TypeError):
            prefixes((0.5, 1))

    def test_paper_margin_has_explicit_hypotheses_and_positive_exact_bound(self):
        receipt = paper_seed_margin()
        self.assertGreater(receipt["unit_coefficient_l2_target_radius_squared_lower"], 0)
        self.assertLess(receipt["unit_coefficient_l2_target_radius_squared_lower"], F(1, 10**400))
        self.assertFalse(receipt["paper_all_pairs_uniform_mu_computed"])

    def test_frozen_experiment(self):
        result = experiment()
        self.assertTrue(all(result["checks"].values()))
        self.assertEqual(len(result["shift_rows"]), 9)


if __name__ == "__main__":
    unittest.main()
