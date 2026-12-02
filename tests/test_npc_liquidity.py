import itertools
import unittest

from research.npc_liquidity.oracle import (
    Query, greedy_actions, minimum_reserve, optimal_savings, prefix_oracle,
    score_actions,
)


class LiquidityTests(unittest.TestCase):
    def test_exhaustive_reserve(self):
        count = 0
        for n in range(7):
            for savings in itertools.product(range(-2, 3), repeat=n):
                self.assertEqual(minimum_reserve(savings), prefix_oracle(savings))
                count += 1
        self.assertEqual(count, 19531)

    def test_dp_matches_exhaustive(self):
        kinds = (Query(0, 2), Query(1, 1), Query(3, 0))
        count = 0
        for n in range(6):
            for qs in itertools.product(kinds, repeat=n):
                for setup, retention, reserve in itertools.product(range(3), range(2), range(3)):
                    kw = dict(setup=setup, retention=retention, reserve=reserve)
                    scores = [score_actions(qs, actions, **kw)
                              for actions in itertools.product((False, True), repeat=n)]
                    exact = max(s for s in scores if s is not None)
                    self.assertEqual(optimal_savings(qs, **kw), exact)
                    greedy = score_actions(qs, greedy_actions(qs, **kw), **kw)
                    self.assertIsNotNone(greedy)
                    self.assertLessEqual(greedy, exact)
                    count += 1
        self.assertEqual(count, 6552)

    def test_delayed_reuse(self):
        qs = [Query(3, 1)] * 4
        kw = dict(setup=5, retention=0, reserve=5)
        self.assertEqual(optimal_savings(qs, **kw), 3)
        self.assertEqual(score_actions(qs, greedy_actions(qs, **kw), **kw), 0)

    def test_upfront_admission_gate(self):
        qs = [Query(100, 0)]
        self.assertEqual(optimal_savings(qs, setup=5, retention=0, reserve=4), 0)
        self.assertIsNone(score_actions(qs, [True], setup=5, retention=0, reserve=4))
        self.assertEqual(optimal_savings(qs, setup=5, retention=0, reserve=5), 95)

    def test_eviction_and_readmission(self):
        qs = [Query(8, 0), Query(0, 20), Query(8, 0)]
        kw = dict(setup=3, retention=1, reserve=3)
        self.assertEqual(optimal_savings(qs, **kw), 8)
        self.assertEqual(score_actions(qs, [True, False, True], **kw), 8)

    def test_negative_cost_rejected(self):
        with self.assertRaises(ValueError):
            Query(-1, 0)
        with self.assertRaises(ValueError):
            optimal_savings([], setup=-1, retention=0, reserve=0)


if __name__ == '__main__':
    unittest.main()
