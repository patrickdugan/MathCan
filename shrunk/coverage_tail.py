"""Finite-bin coverage moments and an optimized upper bound for the maximum.

evaluate_tail(B, k, t, m, U, eps, *, dps=60, method="auto") returns a dict.
Unqualified moments refer to exactly m balls. The cutoff excludes occupancies
>= r0. See coverage_tail.md for the proofs and numerical guarantees.

With at most one ball per bin on average, large instances use bounded
inclusion-exclusion and a logarithmic search. The exact counting algorithm
remains available via method="exact". Requires Python 3.11 or later.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from decimal import (
    MAX_EMAX,
    MIN_EMIN,
    ROUND_CEILING,
    ROUND_FLOOR,
    Context,
    Decimal,
    localcontext,
)
from fractions import Fraction
from math import comb

__all__ = ["evaluate_tail"]


def _first_terms(k, t):
    return [((-1) ** i * comb(k, i), t ** (k - i) * (t - 1) ** i) for i in range(k + 1)]


def _second_terms(k, t):
    """Terms of the conditional second moment with coefficients and bases scaled by t**k."""
    for i in range(k + 1):
        for j in range(k - i + 1):
            scale = t ** (k - i - j)
            coef = comb(k, i) * comb(k - i, j) * (1 - 2 * t) ** i * (t - 1) ** j
            yield scale * coef, scale * (t - 1) ** i * (t - 2) ** j


def _poisson(B, k, t, m, first, second, dps):
    """Evaluate the two Poisson PGFs. Cancel constant terms before subtracting."""
    T = t**k
    # Extra digits cover alternating coefficients, a small load and the
    # t^(-2k) scale. Separate the constant 1 even at very high saturation.
    guard = 20 + k + (B * m * T * T).bit_length() * 30103 // 100000
    with localcontext(prec=dps + guard):

        def pgf(x):
            return (Decimal(m * (x - T)) / (B * T)).exp()

        a = sum(c * pgf(x) for c, x in first[1:])
        b = sum(c * pgf(x) for c, x in second[1:]) / T
        mean = 1 + a
        var = (b - 2 * a - a * a) / B
    return +mean, +var


def _power_moments(B, k, m):
    """Return T_k, T_2k, and the exact binomial kth power moment."""
    row = [1]
    for n in range(1, 2 * k + 1):
        row.append(0)
        for j in range(n, 0, -1):
            row[j] = row[j - 1] + j * row[j]
        row[0] = 0
        if n == k:
            half = row.copy()

    def moment(coeffs, falling=False):
        total, product = 0, 1
        for j, c in enumerate(coeffs[1:], 1):
            product *= (m - j + 1) if falling else m
            total = B * total + c * product
        return Fraction(total, B ** (len(coeffs) - 1))

    return moment(half), moment(row), moment(half, falling=True)


@dataclass(frozen=True)
class _Moments:
    """Unnormalized sums of Y and Y^2 over equally likely marked assignments."""

    count: int
    first: int
    second: int

    @property
    def variance_numerator(self):
        return self.second * self.count - self.first**2


def _unconditional(B, k, t, m, dps):
    """Exact fixed-size PGFs, including the distinct-bin cross moment."""
    T = t**k
    base = (B - 1) * T
    D = (B * T) ** m
    first = _first_terms(k, t)
    second = list(_second_terms(k, t))
    a = T * sum(c * (base + x) ** m for c, x in first)
    b = T * sum(c * (base + x) ** m for c, x in second)
    cross = 0
    if B > 1:
        cross = (
            T
            * T
            * sum(
                c * d * ((B - 2) * T + x + y) ** m for c, x in first for d, y in first
            )
        )
    moments = _Moments(D, a, b)
    var = Fraction((b + (B - 1) * cross) * D - B * a * a, B * (D * T) ** 2)
    pm, pv = _poisson(B, k, t, m, first, second, dps)
    # Expected change in fractional bin coverage on adding a ball.
    delta = Fraction(
        sum(c * (x - T) * (base + x) ** (m - 1) for c, x in first),
        T * (B * T) ** (m - 1),
    )
    return moments, var, pm, pv, delta


def _capped_counts(bins, m, cap):
    """n! [z^n] (sum_{j=0}^cap z^j/j!)^bins for n=0,...,m."""
    counts = [1]
    # Differentiate H(z)^bins, then use H (H^bins)' = bins H' H^bins.
    for n in range(1, m + 1):
        if n <= cap:
            counts.append(bins**n)
        elif n > bins * cap:
            counts.append(0)
        else:
            value, choose = 0, 1
            for j in range(1, cap + 1):
                following = choose * (n - j) // j
                value += (bins * choose - following) * counts[n - j]
                choose = following
            counts.append(value)
    return counts


def _mark_sums(k, t, r):
    """Sums of Y and Y squared over all (t**k)**r sequences of marks."""
    p = t**r
    q = (t - 1) ** r
    one = t * (p - q)
    two = one + t * (t - 1) * (p - 2 * q + (t - 2) ** r)
    return one**k, two**k


def _conditional(B, k, t, m, cap, marks):
    """Count allocations with every occupancy <= cap and sum Y, Y^2."""
    rest = _capped_counts(B - 1, m, cap)
    count = a = b = 0
    for r in range(max(0, m - (B - 1) * cap), cap + 1):
        ways = comb(m, r) * rest[m - r]
        if r not in marks:
            y, y2 = _mark_sums(k, t, r)
            outside = (t**k) ** (m - r)
            marks[r] = outside * y, outside * y2
        y, y2 = marks[r]
        count += ways
        a += ways * y
        b += ways * y2
    return count, _Moments(count * (t**k) ** m, a, b)


def _support(B, k, t, m, cap):
    """Largest total covered tuple count at this feasible cap."""
    h = min(t, cap)
    full, left = divmod(min(m, B * h), h)
    return full * h**k + left**k


@dataclass(frozen=True)
class _Cut:
    cap: int
    good: int  # number of unmarked allocations obeying the cap
    num: int  # conditional Bernstein factor = exp(-num/den)
    den: int  # den == 0 represents a zero probability bound


def _cut(B, k, t, m, cutoff, good, moments, target):
    if target > _support(B, k, t, m, cutoff):
        return _Cut(cutoff, good, 1, 0)
    D = moments.count
    gap = target * D - B * moments.first
    if gap <= 0:
        return _Cut(cutoff, good, 0, 1)
    v = moments.variance_numerator
    if v == 0:
        return _Cut(cutoff, good, 1, 0)
    upper = min(t, cutoff) ** k * D - moments.first
    return _Cut(cutoff, good, 3 * gap**2, 6 * B * v + 2 * upper * gap)


def _exp_bound(num, den, ctx, up):
    """Outward bound for exp(-num/den). Decimal.exp rounds to nearest."""
    if not den:
        return Decimal(0)
    if not num:
        return Decimal(1)
    x = Decimal(-num) / den
    y = x.exp()
    return (
        min(Decimal(1), ctx.next_plus(y)) if up else max(Decimal(0), ctx.next_minus(y))
    )


def _score(cut, total, up):
    """Outward bound on Pr(bad) + Pr(good) * Bernstein."""
    with localcontext(rounding=ROUND_CEILING if up else ROUND_FLOOR) as ctx:
        beta = _exp_bound(cut.num, cut.den, ctx, up)
        return min(Decimal(1), (Decimal(total - cut.good) + cut.good * beta) / total)


def _better(new, old, total):
    """Compare before union clipping. Prefer the larger cap on an exact tie."""
    if not new.num or not old.num:
        if bool(new.num) == bool(old.num):
            return new.cap > old.cap
        return bool(new.num)
    if not new.den and not old.den:
        return (new.good, new.cap) > (old.good, old.cap)
    # More good allocations and a smaller conditional factor always win.
    delta = new.num * old.den - old.num * new.den
    if new.good >= old.good and delta >= 0:
        return True
    if new.good <= old.good and delta <= 0:
        return False
    with localcontext() as ctx:
        while True:
            if _score(new, total, True) < _score(old, total, False):
                return True
            if _score(old, total, True) < _score(new, total, False):
                return False
            ctx.prec *= 2


def _can_stop(B, k, t, m, cap, target, raw, restricted, best, total):
    """Certify that no larger cap can improve the incumbent.

    For later caps the excluded probability is at most lost/D. Their
    conditional means and variances are at least mu - lost*H/D and
    v - lost*H^2/D. Use the smallest possible range endpoint as well.
    """
    if not restricted.variance_numerator:
        return False
    D = raw.count
    lost = D - restricted.count
    H = min(t, m) ** k
    a = max(0, raw.first - lost * H)
    v = max(0, raw.variance_numerator - lost * D * H**2)
    upper = min(t, cap + 1) ** k
    if B * upper < target:
        return False
    gap = target * D - B * a
    if gap <= 0:
        return True
    denom = 6 * B * v + 2 * (upper * D - a) * gap
    lower = _Cut(cap + 1, total, 3 * gap**2, denom)
    return _score(lower, total, False) > _score(best, total, True)


def _optimize(B, k, t, m, target, moments):
    total = B**m
    best = _cut(B, k, t, m, m, total, moments, target)
    # With t=1 the capped Bernoulli mean can only increase (see the proof).
    if not best.den or t == 1:
        return best
    # Below the first attainable cap only the largest cap can win.
    low = (m + B - 1) // B
    start = low
    while start < m and _support(B, k, t, m, start) < target:
        start += 1
    marks = {}
    for cap in range(max(low, start - 1), m):
        good, conditional = _conditional(B, k, t, m, cap, marks)
        candidate = _cut(B, k, t, m, cap, good, conditional, target)
        if _better(candidate, best, total):
            best = candidate
        if cap >= start and _can_stop(
            B, k, t, m, cap, target, moments, conditional, best, total
        ):
            break
    return best


def _rounded(q, upper=False):
    with localcontext() as ctx:
        if upper:
            ctx.rounding = ROUND_CEILING
        return Decimal(q.numerator) / q.denominator


def _iid_bound(single, U):
    """Compute 1-(1-single)**U by doubling, avoiding loss in the subtraction."""

    def combine(x, y):
        return min(Decimal(1), x + (1 - x) * y)

    result = Decimal(0)
    while U:
        if U & 1:
            result = combine(result, single)
        U //= 2
        single = combine(single, single)
    return result


def _ceil(a, b):
    return -(-a // b)


def _power_interval(x, y, n, unit):
    """Enclose unit*(x/y)**n using O(log n) products of bounded size."""
    lo, hi = unit, unit
    a, b = x * unit // y, _ceil(x * unit, y)
    while n:
        if n & 1:
            lo, hi = lo * a // unit, _ceil(hi * b, unit)
        n >>= 1
        if n:
            a, b = a * a // unit, _ceil(b * b, unit)
    return lo, hi


@dataclass(frozen=True)
class _Bounds:
    """One side of moment enclosures in units 1/D and 1/D**2."""

    D: int
    mean: int
    variance: int

    def restrict(self, good):
        # E[Y | A] <= E[Y]/p and Var(Y | A) <= Var(Y)/p for p = P(A).
        return _Bounds(
            self.D, _ceil(self.D * self.mean, good), _ceil(self.D * self.variance, good)
        )


def _fast_moments(B, k, t, m, eps, dps):
    """Interval PGFs for the fixed-size law, avoiding (B*t**k)**m."""
    T = t**k
    base = B * T
    first = _first_terms(k, t)
    second = list(_second_terms(k, t))
    pm, pv = _poisson(B, k, t, m, first, second, dps)
    # Allow for signed sums, cancellation of the cross moment and the
    # width amplification from m-th powers. Refine close lattice thresholds.
    guard = 24 + k + (base**2 * B**2 * m**2).bit_length() * 30103 // 100000

    def pgf(terms, n, scale):
        lo = hi = 0
        for c, x in terms:
            if c:
                lower, upper = _power_interval(x, base, n, scale)
                if c < 0:
                    lower, upper = upper, lower
                lo += c * lower
                hi += c * upper
        return lo, hi

    def level(a, den):
        return _ceil((eps.numerator + eps.denominator) * B * a, eps.denominator * den)

    for extra in (0, dps + 30):
        D = 10 ** (dps + guard + extra)
        mean_lo, mean_hi = pgf(((T * c, base - T + x) for c, x in first), m, D)
        mean_lo = max(0, mean_lo)
        target, target_hi = level(mean_lo, D), level(mean_hi, D)
        if target == target_hi:
            break
        # This includes exact ties. Limit the bit cost of resolving them.
        if m * base.bit_length() <= 200_000:
            num = T * sum(c * (base - T + x) ** m for c, x in first)
            target = target_hi = level(num, base**m)
            break
    second_lo, second_hi = pgf(((T * c, base - T + x) for c, x in second), m, D)
    cross_lo, cross_hi = (
        pgf(
            ((T * T * g * h, base - 2 * T + x + y) for g, x in first for h, y in first),
            m,
            D,
        )
        if B > 1
        else (0, 0)
    )
    delta, _ = pgf(((g * (x - T), base - T + x) for g, x in first), m - 1, D)
    # Keep both endpoints through the signed variance calculation.
    vlo = max(0, (second_lo + (B - 1) * cross_lo) * D - B * mean_hi**2)
    vhi = (second_hi + (B - 1) * cross_hi) * D - B * mean_lo**2
    var = Fraction(vlo + vhi, 2 * B * (D * T) ** 2) if m > 1 else Fraction(0)
    mean = Fraction(mean_lo + mean_hi, 2 * D * T)
    bounds = (
        _Bounds(D, mean_hi, second_hi * D - mean_lo**2) if B > 1 else _Bounds(D, D, 0)
    )
    lower = _Bounds(D, mean_lo, max(0, second_lo * D - mean_hi**2)) if B > 1 else bounds
    return (
        bounds,
        lower,
        mean,
        var,
        pm,
        pv,
        Fraction(max(0, delta), D * T),
        target,
        target_hi,
    )


def _overflow_counts(prev, j, h, limit):
    """Count assignments of j*h+a labels to j bins with each load >= h.

    Remove the last label. Either the selected bin remains full enough
    or it had exactly h labels. This gives a linear recurrence in a.
    """
    counts = []
    last = 0
    for a in range(limit + 1):
        last = j * (last + comb(j * h + a - 1, h - 1) * prev[a])
        counts.append(last)
    return counts


def _intersection(B, m, h, j, counts, marked, D):
    """Enclose one positive inclusion-exclusion term in all three sums.

    One bin is tagged, with load r<h. Exactly j *specified* other bins
    must overflow. Further bins are unrestricted. counts[a] is the number
    of ways to put j*h+a balls into those j bins.
    """
    start = j * h
    choices = comb(B - 1, j)
    left = B - j - 1
    error = 0
    # First omit the unrestricted bins. For each possible group total n
    # the common weight is choices*C[j,a]*binom(m,n)/B**n.
    terms = []
    choose = comb(m, start)
    denom = B**start
    for a, count in enumerate(counts):
        n = start + a
        numerator = choices * count * choose
        if j and a >= j and n < m:
            # Successive omitted weights have ratio <= j/(a+1) < 1.
            remainder = _ceil(D * numerator * (a + 1), denom * (a + 1 - j))
            if remainder <= 1 or a == len(counts) - 1:
                error = remainder
                break
        terms.append((numerator, denom))
        if n == m:
            break
        choose = choose * (m - n) // (n + 1)
        denom *= B

    # At fixed n, consecutive tagged loads have a simple probability
    # ratio. Keep only fixed-point endpoints in this inner loop.
    lo, hi = [0] * h, [0] * h
    remaining = m - start - len(terms) + 1
    pl, pu = _power_interval(left, B, remaining, D)
    for numerator, denom in reversed(terms):
        wl, wu = pl * numerator // denom, _ceil(pu * numerator, denom)
        lo[0] += wl
        hi[0] += wu
        for r in range(1, min(h, remaining + 1)):
            wl = wl * (remaining - r + 1) // (r * left)
            wu = _ceil(wu * (remaining - r + 1), r * left)
            lo[r] += wl
            hi[r] += wu
        remaining += 1
        pl, pu = pl * left // B, _ceil(pu * left, B)

    def sums(weights):
        return [sum(w * row[i] for w, row in zip(weights, marked)) for i in range(3)]

    scale = marked[0][0]
    return [x // scale for x in sums(lo)], [_ceil(x, scale) for x in sums(hi)], error


def _small_cap(B, k, t, m, s, raw, depth, excess):
    """Bound probabilities and conditional moments by Bonferroni sums."""
    D = raw.D
    T = t**k
    H = min(s, t) ** k
    h = s + 1
    # Each row contains T**s times the conditional moments 1, E[Y], E[Y**2].
    marked = []
    for r in range(h):
        one, two = _mark_sums(k, t, r)
        marked.append((T**s, one * T ** (s - r), two * T ** (s - r)))

    lower = [0, 0, 0]
    upper = [D, D * H, D * H**2]
    partial_lo = [0, 0, 0]
    partial_hi = [0, 0, 0]
    max_j = min(B - 1, m // h)
    counts = [1] + [0] * excess
    for j in range(min(max_j, depth) + 1):
        if j:
            counts = _overflow_counts(counts, j, h, excess)
        lo, hi, error = _intersection(B, m, h, j, counts if j else [1], marked, D)
        for i in range(3):
            hi[i] += error * H**i
            partial_lo[i] += -hi[i] if j % 2 else lo[i]
            partial_hi[i] += -lo[i] if j % 2 else hi[i]
            if j % 2 or j == max_j:
                lower[i] = max(lower[i], partial_lo[i])
            if not j % 2 or j == max_j:
                upper[i] = min(upper[i], partial_hi[i])
        # Once the term is of the order of fixed-point rounding noise the
        # accumulated Bonferroni intervals already provide valid endpoints.
        if j and hi[0] <= 2 * h * (excess + 1):
            break
    good = lower[0]
    if not good:
        return D, _Bounds(D, H * D, H**2 * D**2), D - upper[0], _Bounds(D, 0, 0)
    general = raw.restrict(good)
    mean_lo = lower[1] * D // upper[0]
    mean_hi = min(general.mean, _ceil(upper[1] * D, good))
    var_hi = min(general.variance, _ceil(upper[2] * D * D, good) - mean_lo**2)
    var_lo = max(0, lower[2] * D**2 // upper[0] - mean_hi**2)
    return (
        D - good,
        _Bounds(D, mean_hi, var_hi),
        D - upper[0],
        _Bounds(D, mean_lo, var_lo),
    )


@dataclass(frozen=True)
class _Choice:
    cap: int
    bad: Decimal
    beta: Decimal
    single: Decimal


def _choose(B, k, t, m, target, s, bad, bounds, *, up=True):
    """Enclose the score on the same side as the supplied moments and bad."""
    rounding = ROUND_CEILING if up else ROUND_FLOOR
    D = bounds.D
    gap = target * D - B * bounds.mean
    if target > _support(B, k, t, m, s):
        beta = Decimal(0)
    elif gap <= 0:
        beta = Decimal(1)
    else:
        den = 6 * B * bounds.variance + 2 * (min(t, s) ** k * D - bounds.mean) * gap
        with localcontext(rounding=rounding) as ctx:
            beta = _exp_bound(3 * gap**2, den, ctx, up)
    with localcontext(rounding=rounding):
        single = min(Decimal(1), bad + (1 - bad) * beta)
    return _Choice(s, bad, beta, single)


def _log_bad(B, m, s):
    """Upper log bound on P(max R > s) for s>=4, m<=B."""
    h = s + 1
    # ln rounds to nearest even irrespective of the arithmetic context.
    with localcontext(rounding=ROUND_CEILING):
        ratio = Decimal(m) / (B * h)
        return (
            Decimal(B).ln().next_plus()
            + h * (1 + ratio.ln().next_plus())
            + Decimal(-m) / B
            + Decimal(4 * h).ln().next_minus().copy_negate() / 2
        )


def _bad(B, m, s):
    value = _log_bad(B, m, s)
    return Decimal(1) if value >= 0 else min(Decimal(1), value.exp().next_plus())


def _far_caps(B, k, t, m, target, first, bounds):
    """Locate the minimum of the smooth large-cap envelope by bisection.

    Only the choice of trial points uses the derivative. Each returned
    point is independently evaluated with outward rounding.
    """
    last = min(m, t) - 1
    if first > last:
        return
    yield first
    yield last
    if target > _support(B, k, t, m, last):
        return
    lo, hi = first, last
    while lo < hi:
        s = (lo + hi) // 2
        if target > _support(B, k, t, m, s):
            lo = s + 1
        else:
            hi = s
    if lo > first:
        yield lo - 1
    yield lo
    D = bounds.D
    gap = target * D - B * bounds.mean
    if gap <= 0:
        return
    # Compare -Q'(s) and beta'(s) in logs. Both can be smaller than
    # Decimal's exponent range even at moderate input digit lengths.
    hi = last
    while lo < hi:
        s = (lo + hi) // 2
        h = s + 1
        den = 6 * B * bounds.variance + 2 * (s**k * D - bounds.mean) * gap
        z = Decimal(3 * gap**2) / den
        decay = (Decimal(B * h) / m).ln() + Decimal(1) / (2 * h)
        slope = Decimal(2 * k * s ** (k - 1) * D * gap) / den
        if _log_bad(B, m, s) + decay.ln() + z > (z * slope).ln():
            lo = s + 1
        else:
            hi = s
    yield from range(max(first, lo - 2), min(last, lo + 1) + 1)


def _later_beta_lower(B, target, H, D, partial_mean, partial_second):
    """Lower bound for every later Bernstein factor once support suffices.

    Conditioning on the other bins also staying below a cap tilts a
    truncated binomial toward larger loads. Hence both partial raw moments
    are lower bounds. If the conditional mean reaches target/B, beta is one.
    Otherwise subtracting (target/B)**2 lower bounds the variance.
    """
    gap = target * D - B * partial_mean
    if gap <= 0:
        return Decimal(1)
    v = max(0, partial_second * D - _ceil(target * D, B) ** 2)
    den = 6 * B * v + 2 * (H * D - partial_mean) * gap
    with localcontext(rounding=ROUND_FLOOR) as ctx:
        return _exp_bound(3 * gap**2, den, ctx, False)


def _bad_lower(B, m, s):
    """Lower-bound max-load overflow via a binomial point mass and NA."""
    if s >= m:
        return Decimal(0)
    h = s + 1
    with localcontext(rounding=ROUND_FLOOR):
        # Robbins' upper factorial bound, with 2*pi < 6.283186.
        log_root = (
            Decimal(6283186 * h).ln().next_plus().copy_negate()
            + Decimal(1000000).ln().next_minus()
        ) / 2
        log_mass = (
            Decimal(B).ln().next_minus()
            + h * (1 + (Decimal(m) / (B * h)).ln().next_minus())
            + log_root
            + Decimal(-1) / (12 * h)
            + Decimal(-h * (h - 1)) / (2 * (m - h + 1))
            + Decimal(h - m) / (B - 1)
        )
        # Include the next point mass as well.
        ratio = Decimal(m - h) / ((h + 1) * (B - 1))
        weight = max(Decimal(0), log_mass.exp().next_minus()) * (1 + ratio)
        with localcontext(rounding=ROUND_CEILING):
            denom = 1 + weight
        return weight / denom


def _witness_upper(B, m, choice):
    """Upper bound the ideal minimum at the returned cap, without changing F."""
    h = choice.cap + 1
    if h > m or choice.bad == 0:
        return choice.single
    with localcontext(rounding=ROUND_CEILING):
        log_root = (
            Decimal(6283185 * h).ln().next_minus().copy_negate()
            + Decimal(1000000).ln().next_plus()
        ) / 2
        log_mass = (
            Decimal(B).ln().next_plus()
            + h * (1 + (Decimal(m) / (B * h)).ln().next_plus())
            + log_root
            + Decimal(-1) / (12 * h + 1)
            + Decimal(-h * (h - 1)) / (2 * m)
            + Decimal(h - m) / B
        )
        if log_mass >= 0:
            return choice.single
        den = (h + 1) * (B - 1)
        bad = min(choice.bad, log_mass.exp().next_plus() * den / (den - m + h))
        return min(choice.single, bad + (1 - bad) * choice.beta)


def _suffix_lower(B, k, t, m, target, first, lower):
    """Cover every remaining integer cap, independent of the search heuristic."""

    def beta(s):
        return _choose(B, k, t, m, target, s, Decimal(0), lower, up=False).beta

    # Find a useful split. Any split is valid because actual overflow is
    # decreasing and beta(s) is nondecreasing with common lower moments.
    lo, hi = first, m
    while lo < hi:
        mid = (lo + hi) // 2
        if _bad_lower(B, m, mid) > beta(mid):
            lo = mid + 1
        else:
            hi = mid
    left, right = max(first, lo - 2), min(m, lo + 2)
    floor = Decimal(1)
    if left > first:
        floor = min(floor, _bad_lower(B, m, left - 1))
    if right < m:
        floor = min(floor, beta(right + 1))
    for s in range(left, right + 1):
        score = _choose(B, k, t, m, target, s, _bad_lower(B, m, s), lower, up=False)
        floor = min(floor, score.single)
    return floor


def _fast_optimize(B, k, t, m, target, target_hi, raw, raw_lo, dps):
    D = raw.D
    best = _choose(B, k, t, m, target, m, Decimal(0), raw)
    floor = _choose(B, k, t, m, target_hi, m, Decimal(0), raw_lo, up=False).single
    if not best.single or t == 1 or m == 1:
        return best, floor

    # For all larger caps a single pair of conditional moment bounds
    # suffices. The overflow probability decreases faster than exponentially.
    first = min(m, 3 * k + 4)
    tolerance = Decimal(1).scaleb(-dps - 5)
    while first < m and _bad(B, m, first) > tolerance:
        first += 1
    if first < m:
        with localcontext(rounding=ROUND_CEILING):
            lost = int(
                (_bad(B, m, first) * D).to_integral_value(rounding=ROUND_CEILING)
            )
        uniform = raw.restrict(D - lost)
        for s in set(_far_caps(B, k, t, m, target, first, uniform)):
            trial = _choose(B, k, t, m, target, s, _bad(B, m, s), uniform)
            if (trial.single, -s) < (best.single, -best.cap):
                best = trial

    # At most O(k + dps + log B) caps, regardless of m. For each one,
    # avoid inclusion-exclusion if even its bad event loses to the incumbent.
    depth = max(12, dps // 3)
    excess = max(32, dps)
    partial_mean = partial_second = 0
    mass, _ = _power_interval(B - 1, B, m, D)
    for s in range(1, first):
        mass = mass * (m - s + 1) // (s * (B - 1))
        one, two = _mark_sums(k, t, s)
        den = t ** (k * s)
        partial_mean += mass * one // den
        partial_second += mass * two // den
        if target_hi <= _support(B, k, t, m, s):
            if (
                _later_beta_lower(
                    B, target_hi, min(s, t) ** k, D, partial_mean, partial_second
                )
                >= best.single
            ):
                return best, min(floor, best.single)
        elif target > _support(B, k, t, m, s + 1):
            continue
        h = s + 1
        mass0, _ = _power_interval(B - 1, B, m - h, D)
        mass_h = mass0 * comb(m, h) // B**h
        # Negative association gives P(all loads < h) <= (1-P(R=h))**B.
        _, good_hi = _power_interval(D - mass_h, D, B, D)
        with localcontext(rounding=ROUND_FLOOR):
            bad_lower = Decimal(D - good_hi) / D
            if bad_lower >= best.single:
                floor = min(floor, bad_lower)
                continue
        lost_s, conditional, lost_lo, conditional_lo = _small_cap(
            B, k, t, m, s, raw, depth, excess
        )
        with localcontext(rounding=ROUND_FLOOR):
            bad_lower = max(bad_lower, Decimal(lost_lo) / D)
        score_lo = _choose(
            B, k, t, m, target_hi, s, bad_lower, conditional_lo, up=False
        )
        floor = min(floor, score_lo.single)
        with localcontext(rounding=ROUND_CEILING):
            bad = Decimal(lost_s) / D
        if s >= 4:
            bad = min(bad, _bad(B, m, s))
        trial = _choose(B, k, t, m, target, s, bad, conditional)
        if (trial.single, -s) < (best.single, -best.cap):
            best = trial
    if first < m:
        # The excluded probability is <= lost/D for all remaining caps.
        # Combine full-law bounds with the prefix partial raw moments.
        H = min(m, t) ** k
        lower = _Bounds(
            D,
            max(partial_mean, raw_lo.mean - lost * H),
            max(
                0,
                partial_second * D - uniform.mean**2,
                raw_lo.variance - lost * D * H**2,
            ),
        )
        floor = min(floor, _suffix_lower(B, k, t, m, target_hi, first, lower))
    return best, floor


def evaluate_tail(
    B: int, k: int, t: int, m: int, U: int, eps, *, dps: int = 60, method: str = "auto"
):
    """Return fixed-size moments and rigorous upper bounds for the maximum.

    eps accepts a decimal string, Decimal, Fraction, int, or finite float
    (interpreted via str). dps is the output precision. Bounds round upward.

    auto uses fast for 64 < m <= B and exact otherwise. fast uses interval
    moments and conservative caps. exact runs the original counting search.
    r0 is the first excluded occupancy, m+1 for no truncation. tail_bound
    uses the union bound and iid_tail_bound also uses trial independence.
    tail_gap_lower and tail_gap_upper enclose the excess of tail_bound over
    the ideal exact optimized union bound. They do not bound its excess over
    the true probability. No exact search is needed in fast mode.
    If threshold_count and threshold_count_upper differ, the smaller count
    was used to ensure an upper bound. Increase dps to refine the enclosure.
    """
    for name, n in (("B", B), ("k", k), ("t", t), ("m", m), ("U", U), ("dps", dps)):
        if isinstance(n, bool) or not isinstance(n, int) or n < 1:
            raise ValueError(f"{name} must be a positive integer")
    try:
        eps = Fraction(str(eps) if isinstance(eps, float) else eps)
    except (ValueError, TypeError, OverflowError, ZeroDivisionError) as exc:
        raise ValueError("eps must be finite and nonnegative") from exc
    if eps < 0:
        raise ValueError("eps must be finite and nonnegative")
    if method == "auto":
        method = "fast" if 64 < m <= B else "exact"
    if method not in ("fast", "exact"):
        raise ValueError("method must be 'auto', 'fast' or 'exact'")
    if method == "fast" and m > B:
        raise ValueError("method='fast' requires m <= B")

    with localcontext(Context(prec=dps, Emin=MIN_EMIN, Emax=MAX_EMAX)) as ctx:
        T = t**k
        if method == "fast":
            bounds, bounds_lo, mean, var, pm, pv, delta, target, target_hi = (
                _fast_moments(B, k, t, m, eps, dps)
            )
            na = Fraction(bounds.variance, B * (bounds.D * T) ** 2)
            # Guard digits preserve relative accuracy in the logarithmic search.
            with localcontext(prec=dps + 16 + B.bit_length() * 30103 // 100000):
                choice, floor = _fast_optimize(
                    B, k, t, m, target, target_hi, bounds, bounds_lo, dps
                )
                witness = _witness_upper(B, m, choice)
        else:
            raw, var, pm, pv, delta = _unconditional(B, k, t, m, dps)
            mean = Fraction(raw.first, raw.count * T)
            na = Fraction(raw.variance_numerator, B * (raw.count * T) ** 2)
            level = (1 + eps) * B * T * mean
            target = target_hi = _ceil(level.numerator, level.denominator)
            with localcontext(prec=dps + 10):
                cut = _optimize(B, k, t, m, target, raw)
                total = B**m
                floor = _score(cut, total, False)
                with localcontext(rounding=ROUND_CEILING) as up:
                    choice = _Choice(
                        cut.cap,
                        Decimal(total - cut.good) / total,
                        _exp_bound(cut.num, cut.den, up, True),
                        _score(cut, total, True),
                    )

            witness = choice.single

        tk, t2k, fk = _power_moments(B, k, m)
        touchard_var = (t2k - tk**2) / (B * T * T)
        corrected = touchard_var - Fraction(m, B**2) * delta**2
        result = {
            "method": method,
            "expectation": _rounded(mean),
            "variance": _rounded(var),
            "poisson_expectation": pm,
            "poisson_variance": pv,
            "touchard_upper": _rounded(tk / T, True),
            "expectation_upper": _rounded(min(1, fk / T), True),
            "touchard_variance_upper": _rounded(touchard_var, True),
            "variance_upper": _rounded(min(na, corrected), True),
            "threshold_count": target,
            "threshold_count_upper": target_hi,
            "r0": choice.cap + 1,
        }
        ctx.rounding = ROUND_CEILING
        with localcontext(prec=dps + 10):
            iid = _iid_bound(choice.single, U)
        union = min(Decimal(1), U * choice.single)
        result.update(
            occupancy_tail=+choice.bad,
            conditional_bound=+choice.beta,
            single_trial_bound=+choice.single,
            tail_bound=union,
            iid_tail_bound=min(union, +iid),
        )
        # Lower bounds are on the ideal optimized Bernstein expression,
        # never on the probability of the underlying event.
        with localcontext(rounding=ROUND_FLOOR):
            single_lo = +floor
            union_lo = min(Decimal(1), U * floor)
            iid_lo = _iid_bound(floor, U)
        for name, lo in (
            ("single_trial", single_lo),
            ("tail", union_lo),
            ("iid_tail", iid_lo),
        ):
            result[name + "_optimum_lower"] = lo
            result[name + "_gap_upper"] = result[name + "_bound"] - lo
        # An independent point-mass upper bound at the chosen cap can
        # certify a positive lower bound on the excess of the original F.
        result["tail_optimum_upper"] = min(union, U * witness)
        with localcontext(rounding=ROUND_FLOOR):
            result["tail_gap_lower"] = max(
                Decimal(0), union - result["tail_optimum_upper"]
            )
        return result


def _main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("B", "k", "t", "m", "U"):
        parser.add_argument(name, type=int)
    parser.add_argument("eps")
    parser.add_argument("--method", choices=["auto", "fast", "exact"], default="auto")
    parser.add_argument("--dps", type=int, default=60)
    print(json.dumps(evaluate_tail(**vars(parser.parse_args())), default=str, indent=2))


if __name__ == "__main__":
    _main()
