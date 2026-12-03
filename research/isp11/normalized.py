"""Exact sparse witnesses for normalized powers of the explicit ISP-09 block.

The analytic contraction and uniform lower bounds are established in README.md.
This module replays finite witnesses with Gaussian rational arithmetic.
"""
from dataclasses import dataclass
from fractions import Fraction as F

SOURCE = "23da77d66ad044f4321b5f70d9815cb163973d7f"


@dataclass(frozen=True)
class G:
    re: F = F(0)
    im: F = F(0)

    def __post_init__(self):
        for name in ("re", "im"):
            x = getattr(self, name)
            if type(x) is int:
                object.__setattr__(self, name, F(x))
            elif not isinstance(x, F):
                raise TypeError("Gaussian rational coordinates required")

    def __add__(self, other):
        return G(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return G(self.re * other.re - self.im * other.im,
                 self.re * other.im + self.im * other.re)

    def conj(self):
        return G(self.re, -self.im)

    def scale(self, s):
        return G(s * self.re, s * self.im)

    def norm2(self):
        return self.re**2 + self.im**2


ZERO, ONE = G(), G(1)
PHASES = {"+1": ONE, "-1": G(-1), "+i": G(0, 1), "-i": G(0, -1)}


def parameters(m):
    if type(m) is not int or not 1 <= m <= 1_000_000:
        raise ValueError("m must be an integer in 1..1000000")
    D = 8*m*m + 2
    Q = 3*D
    C = 74*m**4
    b = (16*C).bit_length()
    g = F(1, 2*m**3*(1+90*m**3))
    return {"m": m, "copies": D, "dimension": Q,
            "condition_upper": C, "cycle_product": g/4,
            "beta": F(1, 8*m*m), "carry": g, "b": b,
            "algebraic_phase_exponent": 14*b+204,
            "rational_phase_exponent": 14*b+206,
            "degree_min": Q-13, "degree_max": Q-1}


def ab(m, j):
    """Closed form of the prefix coefficients of ISP-09's basis F."""
    D = 8*m*m+2
    if not 0 <= j < D:
        raise ValueError("prefix index out of range")
    if j == D-1:
        return ZERO, ZERO
    parity = j % 2
    return G(-m, F(parity, 2)), G(F(m*m)-F(j+parity, 8), -F(m*parity, 2))


def get(v, i):
    return v.get(i, ZERO)


def norm2(v):
    return sum((x.norm2() for x in v.values()), F(0))


def validate(m, v, w):
    Q = parameters(m)["dimension"]
    for vec in (v, w):
        if not isinstance(vec, dict) or len(vec) > 256:
            raise ValueError("provide at most 256 sparse Gaussian rational coordinates")
        for i, x in vec.items():
            if type(i) is not int or not 0 <= i < Q or not isinstance(x, G):
                raise ValueError("invalid coordinate")
            for f in (x.re, x.im):
                if max(abs(f.numerator).bit_length(), f.denominator.bit_length()) > 128:
                    raise ValueError("input rational exceeds 128 bits")
        if norm2(vec) > 4:
            raise ValueError("vector norm exceeds two")
    if sum((get(v,i).norm2() for i in range(3)), F(0)) < F(1,8):
        raise ValueError("first-slot source norm too small")
    if sum((get(w,i).norm2() for i in range(Q-3,Q)), F(0)) < F(1,8):
        raise ValueError("last-slot target norm too small")


def inverse_coordinate(m, v, i):
    """A coordinate of F^-1 v; F^-1 has upper bandwidth four."""
    j, r = divmod(i, 3)
    D = 8*m*m+2
    result = get(v, i)
    if r >= 1 and j < D-1:
        a, b = ab(m,j)
        result -= a*get(v,i+2)
        if r == 2 and j < D-2:
            a1,_ = ab(m,j+1)
            result += (a*a1-b)*get(v,i+4)
    return result


def adjoint_coordinate(m, w, i):
    """A coordinate of F* w; F* has lower bandwidth four."""
    j,r = divmod(i,3)
    result = get(w,i)
    if r <= 1 and j >= 1:
        a,_ = ab(m,j-1)
        result += a.conj()*get(w,i-2)
    if r == 0 and j >= 2:
        _,b = ab(m,j-2)
        result += b.conj()*get(w,i-4)
    return result


def remainder_product(p, start, remainder):
    weights = (F(1,2), F(1,2), p["carry"])
    value = F(1)
    for j in range(remainder):
        value *= weights[(start+j)%3]
    return value


def pairings(m, v, w):
    """All 13 rationally normalized pairings, in constant boundary workspace."""
    validate(m,v,w)
    p = parameters(m)
    Q, C, beta = p["dimension"], p["condition_upper"], p["beta"]
    a = [inverse_coordinate(m,v,j) for j in range(13)]
    b = [adjoint_coordinate(m,w,Q-1-r).conj() for r in range(13)]
    out = {}
    for ell in range(13):
        k = Q-1-ell
        s = k%3
        value = ZERO
        for j in range(ell+1):
            value += (a[j]*b[ell-j]).scale(remainder_product(p,j,s)/(C*beta**s))
        out[k] = value
    return out


def propose(m,v,w):
    values = pairings(m,v,w)
    score, degree, phase = max(
        ( (z*unit).re, k, name )
        for k,z in values.items() for name,unit in PHASES.items()
    )
    if score <= 0:
        raise ArithmeticError("positive witness theorem failed")
    return {"degree": degree, "phase": phase}


def add_to(vec, i, x):
    if x != ZERO:
        vec[i] = get(vec,i) + x
        if vec[i] == ZERO:
            del vec[i]


def apply(m,v,degree,phase):
    """Independently replay the sparse output in physical coordinates.

    The polynomial coefficient is phase/(C*p^q*beta^s), kept symbolic;
    p is one complete three-edge product and degree=3q+s.
    """
    p = parameters(m)
    Q,D,C,beta = p["dimension"],p["copies"],p["condition_upper"],p["beta"]
    if type(degree) is not int or not p["degree_min"] <= degree <= p["degree_max"]:
        raise ValueError("degree outside witness window")
    if phase not in PHASES:
        raise ValueError("unknown rational phase")
    out = {}
    s = degree%3
    # A complete cycle contributes exactly p in every phase. Removing it
    # leaves only the final zero, one or two weights. No large power is formed.
    weights=(F(1,2),F(1,2),p["carry"])
    for j in range(Q-degree):
        amplitude=inverse_coordinate(m,v,j)
        for t in range(s):
            amplitude=amplitude.scale(weights[(j+t)%3])
        z=(amplitude*PHASES[phase]).scale(1/(C*beta**s))
        i=j+degree
        slot,r=divmod(i,3)
        add_to(out,i,z)
        # Apply F by its sparse columns, rather than using the adjoint.
        if slot>=1 and r<=1:
            a,_=ab(m,slot-1)
            add_to(out,i-2,a*z)
        if slot>=2 and r==0:
            _,b=ab(m,slot-2)
            add_to(out,i-4,b*z)
    return out


def verify(m,v,w,candidate):
    validate(m,v,w)
    p=parameters(m)
    if (not isinstance(candidate,dict) or set(candidate)!={"degree","phase"}
            or type(candidate["degree"]) is not int
            or not isinstance(candidate["phase"],str)
            or candidate["phase"] not in PHASES
            or not p["degree_min"]<=candidate["degree"]<=p["degree_max"]):
        return {"accepted":False,"reason":"malformed_witness"}
    k=candidate["degree"]
    out=apply(m,v,k,candidate["phase"])
    pairing=sum((x*get(w,i).conj() for i,x in out.items()),ZERO)
    lower=F(1,2**p["rational_phase_exponent"])
    # This is a vector-level replay. Operator norm <=1 follows from the
    # written similarity/normalization proof, not this numerical test.
    accepted=pairing.re>=lower and norm2(out)<=norm2(v)
    return {"accepted":accepted,"reason":"exact_sparse_replay",
            "pairing_real":str(pairing.re),"pairing_imag":str(pairing.im),
            "output_norm_squared":str(norm2(out)),
            "guaranteed_exponent":p["rational_phase_exponent"],
            "coefficient":{"phase":candidate["phase"],"condition_divisor":p["condition_upper"],
                           "cycle_product":str(p["cycle_product"]),"cycle_count":k//3,
                           "beta":str(p["beta"]),"remainder":k%3},
            "scope":"finite_exact_vector_replay; operator_bound_from_written_proof"}


def delayed_boundary_pair(m):
    """Admissible pair requiring the earliest degree in the 13-power window."""
    Q=parameters(m)["dimension"]
    D=Q//3
    scale=F(1,m*m)
    a1,_=ab(m,1)
    _,b0=ab(m,0)
    a0,b=ab(m,D-3)
    a2,_=ab(m,D-2)
    v={6:ONE.scale(scale),4:a1.scale(scale),2:b0.scale(scale)}
    w={Q-7:ONE.scale(scale),Q-5:(-a0.conj()).scale(scale),
       Q-3:(a0*a2-b).conj().scale(scale)}
    validate(m,v,w)
    return v,w
