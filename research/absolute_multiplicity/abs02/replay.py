"""Exact ABS-02 radical quotient lattice replay (stdlib only)."""
import hashlib
import json
from math import gcd, isqrt

LIMIT = 256


def factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


def rad(fs):
    r = 1
    for p, _ in fs:
        r *= p
    return r


def coeff(fs, r):
    return sum(e*(r//p) for p, e in fs)


def dot(x, y):
    u, v = x
    w, z = y
    return 2*u*w + 2*v*z - u*z - v*w


def q(x):
    return dot(x, x)


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def submul(y, m, x):
    return (y[0]-m*x[0], y[1]-m*x[1])


def basis(r, s, t):
    k = t*pow(s, -1, r) % r if r > 1 else 0
    return (t, s*k), (0, s*r)


def member(x, r, s, t):
    u, v = x
    return u % t == 0 and v % s == 0 and (u-v) % r == 0


def lift(x, r, s, t):
    u, v = x
    assert member(x, r, s, t)
    # U=st*alpha-rt*beta, V=st*alpha-rs*gamma
    alpha = u*pow(s*t, -1, r) % r if r > 1 else 0
    assert (s*t*alpha-u) % (r*t) == 0
    assert (s*t*alpha-v) % (r*s) == 0
    beta = (s*t*alpha-u)//(r*t)
    gamma = (s*t*alpha-v)//(r*s)
    return alpha, beta, gamma


def reduce_basis(x, y):
    while True:
        if q(y) < q(x):
            x, y = y, x
        a, b = q(x), dot(x, y)
        if 2*abs(b) <= a:
            return x, y
        m = (2*b+a)//(2*a)
        y = submul(y, m, x)


def brute_shortest(r, s, t, bound):
    # Q(U,V) >= max(U^2,V^2). Include all feasible points in the box.
    m = isqrt(bound)
    best = bound
    for i in range(-(m//t), m//t+1):
        for j in range(-(m//s), m//s+1):
            x = (i*t, j*s)
            if x != (0, 0) and member(x, r, s, t):
                best = min(best, q(x))
    return best


def main():
    fs = {n: factors(n) for n in range(1, LIMIT+1)}
    radv = {n: rad(f) for n, f in fs.items()}
    stats = dict(triples=0, exact_basis_checks=0, lift_checks=0,
                 hermite_checks=0, brute_svp_checks=0, derivative_nonzero=0,
                 derivative_shortest=0, derivative_scalar_zero=0,
                 radical_collision_triples=0)
    groups = {}
    h = hashlib.sha256()
    max_ratio = (0, 1, None)
    scalar_zero_examples = []
    shortest_examples = []
    for c in range(2, LIMIT+1):
        for a in range(1, c//2+1):
            b = c-a
            if gcd(a, b) != 1:
                continue
            r, s, t = radv[a], radv[b], radv[c]
            R = r*s*t
            x, y = basis(r,s,t)
            assert abs(det(x,y)) == R and all(member(v,r,s,t) for v in (x,y))
            stats['exact_basis_checks'] += 1
            for v in (x, y, (2*x[0]-3*y[0], 2*x[1]-3*y[1])):
                i,j,k = lift(v,r,s,t)
                assert v == (s*t*i-r*t*j, s*t*i-r*s*k)
                stats['lift_checks'] += 1
            x,y = reduce_basis(x,y)
            minimum = q(x)
            assert 0 < minimum <= q(y) and 2*abs(dot(x,y)) <= minimum
            assert abs(det(x,y)) == R
            assert minimum*q(y)-dot(x,y)**2 == 3*R*R
            assert minimum <= 2*R
            stats['hermite_checks'] += 1
            # Independent bounded enumeration on every triple.
            assert minimum == brute_shortest(r,s,t,minimum)
            stats['brute_svp_checks'] += 1
            i,j,k = (coeff(fs[n],radv[n]) for n in (a,b,c))
            v = (s*t*i-r*t*j, s*t*i-r*s*k)
            assert member(v,r,s,t)
            qd = q(v)
            stats['derivative_scalar_zero'] += v[0] == 0
            if v[0] == 0:
                scalar_zero_examples.append([a,b,c])
            if qd:
                assert qd >= minimum
                stats['derivative_nonzero'] += 1
                stats['derivative_shortest'] += qd == minimum
                if qd == minimum:
                    shortest_examples.append([a,b,c])
                if qd*max_ratio[1] > max_ratio[0]*minimum:
                    max_ratio = (qd, minimum, [a,b,c])
            groups.setdefault((r,s,t), []).append((a,b,c))
            row = [a,b,c,r,s,t,minimum,qd]
            h.update((json.dumps(row,separators=(',',':'))+'\n').encode())
            stats['triples'] += 1
    collisions = [v for v in groups.values() if len(v)>1]
    stats['radical_collision_triples'] = sum(map(len,collisions))
    stats['distinct_radical_patterns'] = len(groups)
    stats['colliding_radical_patterns'] = len(collisions)
    assert (1,2,3) in groups[(1,2,3)] and (1,8,9) in groups[(1,2,3)]
    stats['same_lattice_example'] = [list(v) for v in groups[(1,2,3)]]
    stats['max_derivative_to_svp_squared_ratio'] = list(max_ratio)
    stats['scalar_zero_examples'] = scalar_zero_examples
    stats['shortest_examples'] = shortest_examples
    stats['row_sha256'] = h.hexdigest()
    stats['limit'] = LIMIT
    print(json.dumps(stats,sort_keys=True))


if __name__ == '__main__':
    main()
