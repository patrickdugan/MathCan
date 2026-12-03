"""Exact rational estimates for finite polynomial reachability.

The source paper's all-admissible-pairs uniform Reach constant is a separate
object. The estimates here fix a cyclic seed or a stated coordinate family.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction as F

Vector = tuple[F, ...]
Matrix = tuple[Vector, ...]


def exact(value: int | F) -> F:
    if isinstance(value, bool) or not isinstance(value, (int, F)):
        raise TypeError("integer or Fraction required")
    result = F(value)
    if max(abs(result.numerator).bit_length(), result.denominator.bit_length()) > 4096:
        raise ValueError("rational input exceeds the 4096-bit cap")
    return result


def weights(values: Sequence[int | F]) -> Vector:
    result = tuple(map(exact, values))
    if not 1 <= len(result) <= 63 or any(not 0 <= w <= 1 for w in result):
        raise ValueError("provide 1..63 nonnegative contraction weights")
    return result


def prefixes(values: Sequence[int | F]) -> Vector:
    result = [F(1)]
    for weight in weights(values):
        result.append(result[-1] * weight)
    return tuple(result)


def apply_shift(values: Sequence[int | F], state: Sequence[int | F]) -> Vector:
    w, x = weights(values), tuple(map(exact, state))
    if len(x) != len(w) + 1:
        raise ValueError("shift/state shape mismatch")
    return (F(0), *(weight * a for weight, a in zip(w, x[:-1], strict=True)))


def krylov(values: Sequence[int | F], seed: Sequence[int | F]) -> Matrix:
    w, x = weights(values), tuple(map(exact, seed))
    if len(x) != len(w) + 1:
        raise ValueError("shift/seed shape mismatch")
    columns = []
    for _ in x:
        columns.append(x)
        x = apply_shift(w, x)
    return tuple(tuple(column[i] for column in columns) for i in range(len(x)))


def _solve_lower(k: Matrix, target: Vector) -> Vector:
    solution = []
    for i, row in enumerate(k):
        if row[i] == 0:
            raise ValueError("seed has no full cyclic reach: zero Krylov diagonal")
        residual = target[i] - sum((row[j] * solution[j] for j in range(i)), F(0))
        solution.append(residual / row[i])
    return tuple(solution)


def multiply(a: Matrix, b: Matrix) -> Matrix:
    if not a or not b or len(a[0]) != len(b):
        raise ValueError("matrix product shape mismatch")
    return tuple(tuple(sum((row[k] * b[k][j] for k in range(len(b))), F(0))
                       for j in range(len(b[0]))) for row in a)


def reach_certificate(values: Sequence[int | F], seed: Sequence[int | F]) -> dict:
    """Exact inverse replay and a sharp infinity-norm target-ball radius."""
    k = krylov(values, seed)
    n = len(k)
    identity = tuple(tuple(F(i == j) for j in range(n)) for i in range(n))
    inverse_columns = tuple(_solve_lower(k, tuple(F(i == j) for i in range(n))) for j in range(n))
    inverse = tuple(tuple(col[i] for col in inverse_columns) for i in range(n))
    if multiply(k, inverse) != identity or multiply(inverse, k) != identity:
        raise AssertionError("independent exact inverse replay failed")
    row_norm = max(sum(map(abs, row)) for row in inverse)
    column_norm = max(sum(abs(inverse[i][j]) for i in range(n)) for j in range(n))
    worst_row = max(range(n), key=lambda i: sum(map(abs, inverse[i])))
    witness = tuple(F(1) if a >= 0 else F(-1) for a in inverse[worst_row])
    coefficients = _solve_lower(k, witness)
    if max(map(abs, coefficients)) != row_norm:
        raise AssertionError("coefficient upper bound is not attained")
    determinant = F(1)
    for i in range(n):
        determinant *= k[i][i]
    return {"dimension": n, "krylov": k, "inverse": inverse, "determinant": determinant,
            "inverse_inf_norm": row_norm, "inverse_one_norm": column_norm,
            "coefficient_inf_unit_target_cost": row_norm,
            "unit_coefficient_target_inf_radius": 1 / row_norm,
            "unit_coefficient_target_l2_radius_squared_lower": 1 / (row_norm * column_norm),
            "cost_attaining_target": witness, "cost_attaining_coefficients": coefficients,
            "exact_inverse_replayed": True}


def solve_target(values: Sequence[int | F], seed: Sequence[int | F],
                 target: Sequence[int | F], coefficient_cap: int | F) -> dict:
    k, y, cap = krylov(values, seed), tuple(map(exact, target)), exact(coefficient_cap)
    if len(k) != len(y) or cap < 0:
        raise ValueError("target dimension or coefficient cap invalid")
    coefficients = _solve_lower(k, y)
    output = tuple(sum((a * b for a, b in zip(row, coefficients, strict=True)), F(0)) for row in k)
    if output != y:
        raise AssertionError("polynomial replay failed")
    cost = max(map(abs, coefficients))
    return {"coefficients": coefficients, "coefficient_inf_cost": cost,
            "status": "reachable" if cost <= cap else "coefficient_limited", "exact_replay": True}


def source_family_margin(values: Sequence[int | F], minimum_first_coordinate: int | F,
                         maximum_other_coordinate: int | F) -> F:
    """Uniform l-infinity reach radius on an explicitly restricted seed family.

    Assumptions: |seed[0]| >= eta > 0 and |seed[i]| <= M for i > 0.
    All weights must be strictly positive. A finite Neumann sum bounds K^-1.
    """
    p = prefixes(values)
    eta, other = exact(minimum_first_coordinate), exact(maximum_other_coordinate)
    if eta <= 0 or other < 0 or p[-1] == 0:
        raise ValueError("positive leading coordinate/weights and nonnegative remaining bound required")
    n, smallest = len(p), min(p)
    beta = (n - 1) * other / (eta * smallest)
    return eta * smallest / sum((beta**k for k in range(n)), F(0))


def determinant_margin_squared(dimension: int, determinant_squared: int | F,
                               frobenius_squared_upper: int | F) -> F:
    """σ_min(K)^2 >= det(K)^2 ((n-1)/||K||_F^2)^(n-1), n>=2.

    Inputs are mathematical hypotheses. This routine verifies their signs;
    matrix provenance and the hypotheses need separate evidence.
    """
    if isinstance(dimension, bool) or not isinstance(dimension, int) or not 2 <= dimension <= 64:
        raise ValueError("dimension must be an integer in 2..64")
    det2, f2 = exact(determinant_squared), exact(frobenius_squared_upper)
    if det2 <= 0 or f2 <= 0:
        raise ValueError("positive determinant square and Frobenius bound required")
    return det2 * (F(dimension - 1) / f2) ** (dimension - 1)


def paper_seed_margin() -> dict:
    """Conservative positive margin for the pinned ISP-01 30D cyclic seed.

    The determinant and norm hypotheses were checked by DataGoblin ISP-01.
    This computes their quantitative consequence without copying its matrices.
    """
    epsilon, operator_norm_upper = F(1, 21), F(20, 21)
    determinant = F(1, 2**165) * epsilon**135
    frobenius_squared_upper = sum((operator_norm_upper ** (2 * k) for k in range(30)), F(0))
    margin_squared = determinant_margin_squared(30, determinant**2, frobenius_squared_upper)
    return {"dimension": 30, "epsilon": epsilon, "determinant": determinant,
            "operator_norm_upper": operator_norm_upper, "frobenius_squared_upper": frobenius_squared_upper,
            "unit_coefficient_l2_target_radius_squared_lower": margin_squared,
            "hypotheses_source_commit": "193cf7250173fd48127e0894d722844ac5f8acb2",
            "scope": "fixed_cyclic_seed_conditional_on_pinned_exact_matrix_receipt",
            "paper_all_pairs_uniform_mu_computed": False}


def split_family(m: int) -> dict:
    """Arithmetic certificate for the d=3 multiplier family, with no large matrix."""
    if isinstance(m, bool) or not isinstance(m, int) or not 1 <= m <= 10**6:
        raise ValueError("m must be an integer in 1..1000000")
    tau, pairs = F(1, 2 * m), 4 * m * m
    copies = 2 * pairs + 2
    quadratic_coefficient = pairs * tau**2 - 1
    if quadratic_coefficient != 0 or copies < 7:
        raise AssertionError("multiplier congruence failed")
    return {"m": m, "tau": tau, "imaginary_pairs": pairs, "copies": copies,
            "dimension": 3 * copies, "low_product_coefficients": (F(1), F(0), quadratic_coefficient),
            "coefficient_bound_L": F(4), "normalization_beta": 12 * 4 * tau,
            "source_split_error_upper": 24 * 4 * tau,
            "dense_complex128_bytes": (3 * copies)**2 * 16,
            "large_matrix_allocated": False,
            "scope": "multiplier_and_source_bound_arithmetic; norm-error theorem imported"}


def split_for_tolerance(tolerance: int | F) -> dict:
    delta = exact(tolerance)
    if delta <= 0:
        raise ValueError("positive tolerance required")
    ratio = 48 / delta
    m = ratio.numerator // ratio.denominator + 1
    certificate = split_family(m)
    if not certificate["source_split_error_upper"] < delta:
        raise AssertionError("strict error target failed")
    certificate["requested_strict_tolerance"] = delta
    certificate["previous_integer_fails_strict_target"] = m == 1 or F(48, m - 1) >= delta
    return certificate
