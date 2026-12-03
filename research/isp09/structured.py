"""Matrix-free d=3 ISP block; exact parameter certificates, numerical vector replay."""
from fractions import Fraction as F
import math


def parameters(m):
    if type(m) is not int or not 1 <= m <= 1000000:
        raise ValueError('m must be in 1..1000000')
    t = F(1, 2*m)
    D = 8*m*m+2
    # F basis and inverse norm upper bounds: 5m² and 9m².
    # R = F (4*t H E02) F^-1, so ||R|| <= 90m³.
    eps = t*t / (1+90*m**3)
    delta = 4*t+7*t*t+4*t**3
    return {'m': m, 'copies': D, 'dimension': 3*D, 'tau': t, 'epsilon': eps,
            'R_norm_upper': 90*m**3, 'S_norm_upper': F(1,2)+t*t,
            'split_normalizer': 1+delta, 'split_error_upper': 2*delta/(1+delta)}


def threshold(tolerance):
    tolerance = F(tolerance)
    if not F(0) < tolerance < 2:
        raise ValueError('strict tolerance must be in (0,2)')
    lo, hi = 0, 1
    while parameters(hi)['split_error_upper'] >= tolerance:
        lo, hi = hi, min(1000000, 2*hi)
        if lo == hi:
            raise ValueError('threshold exceeds supported parameter cap')
    while hi-lo > 1:
        mid = (hi+lo)//2
        if parameters(mid)['split_error_upper'] < tolerance:
            hi = mid
        else:
            lo = mid
    return parameters(hi)


def uniform_reach(m):
    """Dyadic lower bound for all admissible pairs, from the written proof."""
    p = parameters(m)
    D = p['copies']
    # Carry weight 4*tau*eps = 1/[2*m³*(1+90*m³)].
    denominator = 2*m**3*(1+90*m**3)
    B = max(p['dimension'].bit_length(),
            (9*m*m).bit_length()+2*D+(D-1)*denominator.bit_length())
    return {'m': m, 'dimension': 3*D, 'similarity_norm_log2_upper': B,
            'uniform_mu_log2_lower': -(66*B+826), 'witness_degrees': [3*D-17, 3*D-1],
            'scope': 'all admissible pairs of this explicit d=3 construction; written proof'}


class Block:
    """Three internal coordinates per slot; O(D) storage and work per application."""
    def __init__(self, m):
        self.p = parameters(m)
        self.D = self.p['copies']
        if self.D > 200000:
            raise ValueError('matrix-free numerical replay capped at 200000 slots')
        self.t = float(self.p['tau'])
        self.eps = float(self.p['epsilon'])
        self.u = [-1+0j] + [1j*self.t,-1j*self.t]*(4*m*m) + [1+0j]
        self.a, self.b = [], []
        h1 = h2 = 0j
        for u in self.u:
            h1 += u
            h2 += u*h1
            self.a.append(h1/(2*self.t))
            self.b.append(h2/(4*self.t*self.t))

    def check(self, v):
        if len(v) != 3*self.D:
            raise ValueError('wrong vector dimension')

    def F(self, v, inverse=False):
        self.check(v)
        out = list(v)
        a,b,D = self.a,self.b,self.D
        sign = -1 if inverse else 1
        for j in range(D-1):
            out[3*j+1] += sign*a[j]*v[3*(j+1)]
            out[3*j+2] += sign*a[j]*v[3*(j+1)+1]
        for j in range(D-2):
            coefficient = a[j]*a[j+1]-b[j] if inverse else b[j]
            out[3*j+2] += coefficient*v[3*(j+2)]
        return out

    def R(self, v):
        z = self.F(v, True)
        out = [0j]*len(z)
        for j in range(self.D-1):
            out[3*(j+1)] = 4*self.t*z[3*j+2]
        return self.F(out)

    def x(self, v):
        self.check(v)
        return [0j if i%3==0 else v[i-1]/2 for i in range(len(v))]

    def y(self, v):
        self.check(v)
        return [(0j if i%3==0 else self.u[i//3]*v[i-1]/2)
                +(self.t*v[i-3] if i>=3 else 0j) for i in range(len(v))]

    def S(self,v):
        return [a+self.eps*b for a,b in zip(self.x(v),self.R(v),strict=True)]

    def split(self,v,plus,minus):
        if abs(plus)>1 or abs(minus)>1:
            raise ValueError('boundary scalars must be in the unit disk')
        y = self.y(v)
        a,b = self.y(y),self.S(y)
        denom = float(self.p['split_normalizer'])
        return [2*((plus+minus)*x+(plus-minus)*z)/denom for x,z in zip(a,b,strict=True)]

    def target(self,v,plus,minus):
        self.check(v)
        out=[0j]*len(v)
        out[2]=minus*v[0]
        out[-1]=plus*v[-3]
        return out
