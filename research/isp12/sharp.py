"""Exact constant and sharpness certificates for the written ISP-12 lemma."""
from fractions import Fraction as F
from math import comb

from research.isp11.normalized import parameters as previous_parameters

SOURCE = "ecff6b9a695ac17fd44df322cfc1da37e82931c2"


def constants():
    r = F(1, 68)
    tail = r / (1-r)
    residual = 1-62*tail-tail**2
    factor = (1-r)*residual
    return {
        "binomial_square_sum": sum(comb(6,j)**2 for j in range(7)),
        "tail_ratio_upper": tail,
        "residual_lower": residual,
        "unweighted_factor_lower": factor,
        "denominator": 14*68**12,
        "dyadic_exponent": 77,
        "previous_exponent": 206,
    }


def verify_constants():
    x = constants()
    return (x["binomial_square_sum"] < 31**2
            and all(comb(6,j) <= 68**(6-j) for j in range(7))
            and x["unweighted_factor_lower"] > F(1,14)
            and x["denominator"] <= 2**x["dyadic_exponent"])


def convolution(a,b):
    if not a or not b or len(a)>13 or len(b)>13:
        raise ValueError("polynomial lengths must be 1..13")
    if any(not isinstance(x,F) for x in (*a,*b)):
        raise TypeError("use exact fractions")
    out = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return tuple(out)


def sharp_pair(t):
    """Unit-l2 rational sequences with max truncated product t^14/4."""
    if not isinstance(t,F) or not 0<t<=F(1,2):
        raise ValueError("0<t<=1/2 required, as a Fraction")
    # Ascending-degree coefficient order.
    a=tuple(x/2 for x in convolution((-t,F(1)),tuple((-t)**(6-j) for j in range(7))))
    b=tuple(x/2 for x in convolution((t,F(1)),tuple(t**(6-j) for j in range(7))))
    return a,b


def sharp_receipt(t):
    a,b=sharp_pair(t)
    product=convolution(a,b)
    expected=(-t**14/4,)+(F(0),)*13+(F(1,4),)
    checks = {
        "product_identity": product==expected,
        "unit_l2": sum(x*x for x in a)<=1 and sum(x*x for x in b)<=1,
        "early_coefficients": abs(a[6])==t and abs(b[6])==t,
        "truncated_maximum": max(map(abs,product[:13]))==t**14/4,
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    return {"h":t,"a":a,"b":b,"product":product,
            "norm_a_squared":sum(x*x for x in a),
            "norm_b_squared":sum(x*x for x in b),
            "maximum_truncated_coefficient":t**14/4,"checks":checks,
            "scope":"sharp_exponent_for_general_convolution_not_isp_boundary_family"}


def improved_parameters(m):
    p=previous_parameters(m)
    b=p["b"]
    # Pairing of normalized S^k is 4c_l. Rational scaling and phase lose
    # at most factor 4, so the rational exponent is 14b+77.
    return {"m":m,"dimension":p["dimension"],"condition_upper":p["condition_upper"],
            "b":b,"algebraic_exponent":14*b+75,
            "rational_exponent":14*b+77,
            "old_rational_exponent":p["rational_phase_exponent"],
            "saved_bits":p["rational_phase_exponent"]-(14*b+77),
            "degree_min":p["degree_min"],"degree_max":p["degree_max"]}
