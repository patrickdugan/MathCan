"""Reproduce the singleton-selection numerical checks with Python and NumPy."""
import math
import numpy as np

H = (4-math.e)/(math.e-2)


def masks(labels, z):
    return np.array([[(a & (g ^ z)).bit_count() % 2 for g in labels]
                     for a in range(1 << max(labels).bit_length())], float)


def optimize(labels, z):
    """Multiplicative update. The directional derivative gives a dual gap."""
    B = masks(labels, z)[:, np.array(labels) != z]
    w = np.full(len(B), 1/len(B))
    for _ in range(50000):
        r = w @ B
        L = np.mean(1/r)
        grad = B @ (1/r**2)/len(r)
        if max(grad)-L < 1e-10:
            break
        w *= grad/L
        w /= w.sum()
    assert max(grad)-L < 1e-8
    # Convexity yields L_opt >= L + min_direction dL = 2L - max(grad).
    assert 2*L-max(grad) > 0
    return w, 4/L, 4/(2*L-max(grad))


def masks_check():
    for N in (4, 5, 6, 8, 15, 16, 31, 32):
        for lo in (0, 1):
            labels = list(range(lo, N+lo))
            bounds = np.array([optimize(labels, z)[1:] for z in labels])
            c2 = bounds[:, 0]
            if lo == 0 and N & (N-1) == 0:
                np.testing.assert_allclose(c2, 2*N/(N-1), atol=1e-8)
            if lo == 1 and N & (N-1) == 0:
                assert abs(c2[-1]-4) < 1e-8
            print(f"N={N:2} first={lo}   one={H*np.mean(c2**2)/math.pi**2:.8f}"
                  f"   many={H*max(c2)**2/4:.8f}   max c^2 gap={max(np.diff(bounds)[:,0]):.2g}")


def explicit_walk():
    """Construct the position x response reflections for uneven masks."""
    rng = np.random.default_rng(1107)
    worst = 0.
    for N in (5, 6, 8, 9):
        labels = list(range(1, N+1))
        for z in (1, N):
            B = masks(labels, z).T
            pi = optimize(labels, z)[0]
            pi = .85*pi + .15/len(pi)
            v = np.sqrt(pi)
            r = B @ pi
            for k in (0, 1, 2):
                n, m = N-1, 13
                g = rng.choice([x-1 for x in labels if x != z], n)
                g[:k] = z-1
                g = np.append(g, z-1)
                t = math.sin(math.pi/(4*m))**2
                D = np.mean(1/(np.delete(r, z-1)-t))
                b = t*D/(1+t*D)
                U = np.sqrt([*([(1-b)/n]*n), b])
                Pi = (np.kron(np.eye(N), np.eye(len(v))-np.outer(v, v))
                      + np.kron(np.outer(U, U), np.outer(v, v)))
                signs = (2*B[g]-1).ravel()
                walk = (2*Pi-np.eye(len(Pi)))*signs
                # Solve the secular equation by monotone bisection.
                miss = g[g != z-1]
                left, right = 0., min(r[miss])
                for _ in range(75):
                    mu = (left+right)/2
                    if np.sum(mu/(r[miss]-mu))/n < k/n+b/(1-b):
                        left = mu
                    else:
                        right = mu
                f = U[:, None]*(B[g]-mu)*v/(r[g, None]-mu)
                f = f.ravel()/np.linalg.norm(f)
                error = np.linalg.norm(Pi @ (signs*f)-(1-2*mu)*f)
                ret = f @ np.linalg.matrix_power(walk, m) @ f
                worst = max(worst, error, abs(ret-math.cos(2*m*math.asin(math.sqrt(mu)))))
                # Test the correction signal itself using an actual reflection pair.
                signal = np.zeros(N)
                signal[miss] = 1/(r[miss]-t)
                ell = np.mean(signal[g[:-1]])-D
                T = 1/min(np.delete(r, z-1)-t)
                c = ell/T
                a = np.array([c, math.sqrt(1-c*c)])
                rotation = (2*np.outer(a, a)-np.eye(2)) @ np.diag([-1., 1.])
                worst = max(worst, abs((rotation @ rotation @ a)[0]-math.sin(5*math.asin(c))))
    assert worst < 1e-10
    print(f"24 explicit walk and correction tests, max error {worst:.3g}")


def finite(m, r, single):
    """Symmetric miss law. Keep both eigenmodes and preparation failure."""
    q = m+12  # one amplification iteration at preparation and at its inverse
    N = q**3
    n = N-1
    u = n/N
    s = math.exp(n*math.log1p(-1/N))
    d = 1-2*s
    if r is None:
        r = N/(2*n)
    k = np.arange(40, dtype=float)
    prob = np.zeros_like(k)
    prob[0] = s
    for j in range(1, len(prob)):
        prob[j] = prob[j-1]*(n-j+1)/(n*j)
    assert abs(sum(prob)-1) < 2e-15
    x = k/n
    t = math.sin(math.pi/(4*m))**2 if single else 0.
    b = t/r
    X = b+(1-b)*x
    # On the common v coordinate and aggregate orthogonal miss coordinate,
    # Pi S Pi has eigenvalues 1-2rX and -1. The two eigenvectors have
    # slopes sqrt((1-X)*r*(1-r))/(r-rX) and its negative reciprocal.
    root = np.sqrt((1-X)*r*(1-r))
    y = root/(r-t)
    ideal = root/(r-r*X)
    leakage = (ideal-y)**2/((1+y*y)*(1+ideal*ideal))
    phase = 2*m*np.arcsin(np.sqrt(r*X))
    ret = (1-leakage)*np.cos(phase)+leakage*(-1)**m
    Z = 1+y*y
    Z0 = 1+(1-b)*u*r*(1-r)/(r-t)**2
    success = np.sin(3*np.arcsin(.5*np.sqrt(Z/Z0)))**2
    ret = 1+success*(ret-1)
    if single:
        # Constant r makes the empirical correction O(K/N), negligible.
        beta = m*(r-t)**2/(r*n*math.sqrt(t*(1-t)))
        amp = (ret+beta/d)/(1+beta/d)
        second = amp**2
    else:
        beta = 2*m*m*r/n
        common = 1-beta*(1/d-u)
        mean = prob @ ret
        var = prob @ ((ret-mean)**2)
        # Average out the other N-1 independent branches exactly.
        second = (ret-common*(mean+(ret-mean)/N))**2+common**2*(N-1)*var/N**2
    score = 2*s*second[0]-prob @ second
    return score*N**2/q**4


if __name__ == '__main__':
    masks_check()
    explicit_walk()
    print("Finite strategies, N=q^3, N independent branches for many")
    print("     q   full one   full many   separated many")
    targets = np.array([4*H/math.pi**2, H, 4*H])
    for q in (32, 64, 128, 256, 512, 1024, 2048, 4096, 8192):
        vals = [finite(q-12, None, True), finite(q-12, None, False), finite(q-12, 1., False)]
        print(f"{q:6}", *(f"{x:11.7f}" for x in vals))
    print(" limit", *(f"{x:11.7f}" for x in targets))
    np.testing.assert_allclose(vals, targets, rtol=.01)
