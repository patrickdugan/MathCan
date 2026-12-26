"""LTS-GYM-01: exact finite cross-checks; no model calls or proof claims."""
import json
from fractions import Fraction


def spiral_geometry(limit):
    """Independent coordinate walker, starting at the origin."""
    dirs = ((1, 0), (0, 1), (-1, 0), (0, -1))
    x = y = xmin = xmax = ymin = ymax = 0
    heading = 3
    for n in range(1, limit + 1):
        distance = 0
        for _ in range(n):
            heading = (heading + (1 if n % 2 else -1)) % 4
            dx, dy = dirs[heading]
            nx = xmax + 1 if dx == 1 else xmin - 1 if dx == -1 else x
            ny = ymax + 1 if dy == 1 else ymin - 1 if dy == -1 else y
            distance += abs(nx - x) + abs(ny - y)
            x, y = nx, ny
            xmin, xmax = min(xmin, x), max(xmax, x)
            ymin, ymax = min(ymin, y), max(ymax, y)
        yield distance


def spiral_formula(n):
    numerator = n**3 - n**2 + 3*n + (0, 1, 2, 1)[n % 4]
    q, r = divmod(numerator, 4)
    if r:
        raise ValueError("nonintegral spiral length")
    return q


def upstream_spiral(limit):
    """Streaming equivalent of the upstream cumulative sum definition."""
    cumulative = previous = step = 0
    for n in range(1, limit + 1):
        start = cumulative + (step + 2) // 2
        for _ in range(n):
            cumulative += (step + 2) // 2
            step += 1
        yield cumulative - start + 1


def flowsnake_blocks(count):
    """Upstream alternating base recurrence and six-term block."""
    b = 3
    for _ in range(count):
        odd = 7 * (b + 10) + 24
        reduced = Fraction(odd + 18, 7)
        if reduced.denominator != 1:
            raise ValueError("nonintegral reduced numerator")
        yield (b, b + 10, odd, odd + 10, int(reduced), odd + 26)
        b = 7 * (odd + 26) + 24


def flowsnake_closed(k):
    q = 49**k
    return tuple(a*q + c for a, c in ((21,-18),(21,-8),(147,-32),(147,-22),(21,-2),(147,-6)))


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def run():
    ns = 256
    blocks = 128
    distances = list(spiral_geometry(ns))
    raw = list(upstream_spiral(ns))
    for n, (g, s) in enumerate(zip(distances, raw), 1):
        require(g == s == spiral_formula(n), f"spiral {n}")
    require(distances[:6] == [1,3,7,15,29,50], "spiral fixture")
    require(distances[27] == 5313, "spiral figure fixture")
    rows = list(flowsnake_blocks(blocks))
    for k, row in enumerate(rows):
        require(row == flowsnake_closed(k), f"block {k}")
    require(rows[0] == (3,13,115,125,19,141), "flowsnake fixture")
    for k in range(blocks-2):
        for p in range(6):
            require(rows[k+2][p] == 50*rows[k+1][p]-49*rows[k][p], f"recurrence {k},{p}")
    spiral_mutations = sum(g != (n**3-n**2+3*n)//4 for n,g in enumerate(distances,1))
    flow_mutations = sum(rows[k+2][p] != 50*rows[k+1][p]-48*rows[k][p] for k in range(blocks-2) for p in range(6))
    require(spiral_mutations > 0 and flow_mutations == 756, "negative control")
    return {"id":"LTS-GYM-01", "status":"finite_checks_passed", "spiral_iterations":ns,
            "spiral_geometry_segments":ns*(ns+1)//2, "flowsnake_blocks":blocks,
            "flowsnake_closed_terms":6*blocks, "flowsnake_recurrence_checks":6*(blocks-2),
            "omitted_spiral_correction_detected":spiral_mutations,
            "wrong_flowsnake_coefficient_detected":flow_mutations,
            "lean_compiled":False,"model_rollouts":0,"novelty_claim":False}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
