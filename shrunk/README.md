# Random tuple coverage and certified tail bounds

This folder contains a standalone Python 3.11+ module. It uses only the standard library.
Run the following commands from this directory.

```sh
python -m unittest -v test_coverage_tail
python coverage_tail.py 1000000000000 4 1000 100000000000 2 0.2 --method fast --dps 60
```

The positional inputs are the bin count, number of coordinates, alphabet size,
number of balls, number of independent trials and relative excess.

```python
from coverage_tail import evaluate_tail

r = evaluate_tail(10**12, 4, 1000, 10**11, 2, "0.2", method="fast")
print(r["tail_bound"])
print(r["tail_optimum_lower"], r["tail_optimum_upper"])
print(r["tail_gap_lower"], r["tail_gap_upper"])
```

The gap measures the excess of the fast union bound over the minimum of the
exact conditional Bernstein expression. It does not measure how far that
expression lies above the true event probability. The example certifies
a relative excess between 25.3113% and 25.3116% without running the exact search.

- [Derivation, algorithms and certificate](coverage_tail.md) covers the full analysis. Section 7 proves the gap bounds.
- [Implementation](coverage_tail.py) includes fast and exact methods. Fast mode requires the number of balls to be at most the number of bins. Auto mode uses fast for more than 64 balls in this regime.
- [Tests](test_coverage_tail.py) include enumeration, 900 small comparisons and unpruned reference scans.
- [Original exact-method notes](exact_derivation.pdf) give the underlying probability model and exact solver. The Markdown version documents the current API and fast method.
- [Downloadable package](coverage_tail.zip) contains the module, tests and both derivations.
