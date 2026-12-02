import itertools
import unittest

from research.npc_liquidity.multi import Action, Certificate, Request, greedy, optimum, score


def brute(requests, certs, cap, reserve):
    # Independent complete subset/action search; no dominance pruning.
    states = [(frozenset(), 0)]
    for q in requests:
        next_states = []
        for cache, balance in states:
            for bits in itertools.product((0, 1), repeat=len(certs)):
                keep = frozenset(k for k, b in enumerate(bits) if b)
                if len(keep) > cap:
                    continue
                for use in (False, True):
                    new = keep - cache
                    if use:
                        if q.key not in keep or not new <= {q.key}:
                            continue
                    elif new:
                        continue
                    admission = certs[q.key].setup if new else 0
                    if reserve + balance < admission:
                        continue
                    value = balance - admission - sum(certs[k].rent for k in keep)
                    if use:
                        value += q.ordinary - q.compact
                    if reserve + value >= 0:
                        next_states.append((keep, value))
        states = next_states
    return max(v for _, v in states)


class MultiTests(unittest.TestCase):
    def test_exhaustive(self):
        kinds = [Request(0, 3, 0), Request(1, 3, 0), Request(0, 0, 2)]
        configurations = [(Certificate(2), Certificate(3)),
                          (Certificate(1, 1), Certificate(2, 1))]
        count = 0
        for n in range(5):
            for qs in itertools.product(kinds, repeat=n):
                for certs, cap, reserve in itertools.product(configurations, range(3), range(4)):
                    kw = dict(capacity=cap, reserve=reserve)
                    exact = optimum(qs, certs, **kw)
                    self.assertEqual(exact, brute(qs, certs, cap, reserve))
                    self.assertLessEqual(score(qs, certs, greedy(qs, certs, **kw), **kw), exact)
                    count += 1
        self.assertEqual(count, 2904)

    def test_capacity(self):
        qs = [Request(k, 5, 0) for k in (0, 1, 0, 1)]
        certs = [Certificate(3), Certificate(3)]
        self.assertEqual(optimum(qs, certs, capacity=1, reserve=6), 9)
        self.assertEqual(optimum(qs, certs, capacity=2, reserve=6), 14)
        self.assertEqual(optimum(qs, certs, capacity=0, reserve=6), 0)

    def test_upfront(self):
        qs = [Request(0, 100, 0)]
        certs = [Certificate(5)]
        self.assertEqual(optimum(qs, certs, capacity=1, reserve=4), 0)
        self.assertEqual(optimum(qs, certs, capacity=1, reserve=5), 95)

    def test_delayed_reuse(self):
        qs = [Request(0, 3, 1)] * 4
        certs = [Certificate(5)]
        kw = dict(capacity=1, reserve=5)
        self.assertEqual(optimum(qs, certs, **kw), 3)
        self.assertEqual(score(qs, certs, greedy(qs, certs, **kw), **kw), 0)

    def test_invalid_plan(self):
        qs = [Request(0, 5, 0)]
        certs = [Certificate(1), Certificate(1)]
        self.assertIsNone(score(qs, certs, [Action(frozenset({1}), False)], capacity=1, reserve=5))
        self.assertIsNone(score(qs, certs, [Action(frozenset(), True)], capacity=1, reserve=5))
        self.assertIsNone(score(qs, certs, [Action(frozenset({0}), True)], capacity=0, reserve=5))


if __name__ == '__main__':
    unittest.main()
