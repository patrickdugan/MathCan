"""Independent bounded mathematical controls; this is not a Lean checker."""
import itertools as it
import json
import math


def replay():
    counts = dict.fromkeys(('product', 'degree_one', 'relax_bound', 'count', 'bounded_zero'), 0)
    for n in range(6):
        for xs in it.product(range(4), repeat=n):
            assert (math.prod(xs) == 0) == (0 in xs)
            counts['product'] += 1
    for a, b in it.product(range(16), repeat=2):
        assert all(a <= d*b for d in range(1, 9)) == (a <= b)
        counts['degree_one'] += 1
    for value, sharp, weak in it.product(range(16), repeat=3):
        assert not (value <= sharp <= weak) or value <= weak
        counts['relax_bound'] += 1
    for n in range(9):
        for choices in it.product(range(3), repeat=n):
            # Each entry: neither predicate, q only, or both.
            p = [v == 2 for v in choices]
            q = [v != 0 for v in choices]
            assert sum(p) <= sum(q)
            counts['count'] += 1
    for n in range(1, 9):
        for bits in it.product((False, True), repeat=n):
            for bound in range(n):
                search = False
                for i in range(bound + 1):
                    search = search or bits[i]
                assert search == any(bits[:bound + 1])
                if not any(bits[bound + 1:]):
                    assert search == any(bits)
                counts['bounded_zero'] += 1
    controls = {
        'zero_divisor': (2*3) % 6 == 0 and 2 % 6 != 0 and 3 % 6 != 0,
        'wrong_degree': 7 <= 2*4 and not 7 <= 4,
        'reversed_bound': 7 <= 9 and not 7 <= 5,
        'missing_inclusion': sum([True]) > sum([False]),
        'missing_completeness': not any([False]*4) and any([False]*4 + [True]),
    }
    assert all(controls.values())
    return {'schema': 'alpoge41-prerequisite-replay-v1', 'counts': counts,
            'total': sum(counts.values()), 'negative_controls': controls,
            'scope': 'bounded independent elementary fixtures; no frontier source or Lean proof checking'}


if __name__ == '__main__':
    print(json.dumps(replay(), indent=2, sort_keys=True))
