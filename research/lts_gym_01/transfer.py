"""LTS-GYM-02: exact recurrence certificates and family-separated CPU pilot.
Python 3.10+, standard library. Optional train_controller.py uses PyTorch.
A task is a periodic interleaving of sums c*binom(k,d)*r**k.
"""
from fractions import Fraction as F
from math import comb
import hashlib
import json
import random
from pathlib import Path

CAP = 64
STAGES = tuple(range(4, CAP + 1, 4))
FAMILIES = {
    "train": ("poly", "geom", "affine", "weighted_geom"),
    "dev": ("two_geom", "poly_geom"),
    "test": ("phase_mixed_affine", "phase_mixed_weighted"),
}
COUNTS = {"train": 30, "dev": 25, "test": 40}


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"))


def digest(x):
    return hashlib.sha256(canonical(x).encode()).hexdigest()


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def divrem(a, b):
    a = trim(a)
    b = trim(b)
    q = [F(0)] * max(0, (len(a) - len(b) + 1))
    while a and len(a) >= len(b):
        i = len(a) - len(b)
        v = F(a[-1]) / F(b[-1])
        q[i] = v
        for j, x in enumerate(b):
            a[i+j] -= v*x
        a = trim(a)
    return trim(q), a


def term(rows, n):
    k, p = divmod(n, len(rows))
    return sum(c*comb(k, d)*r**k for c, d, r in rows[p])


def generating_certificate(rows):
    # Sum_{k>=0} binom(k,d) (r*x)^k = (r*x)^d/(1-r*x)^(d+1).
    # Interleaving substitutes x=z**p and multiplies by z**phase.
    # This proves the common denominator Q and deg P < deg Q.
    p = len(rows)
    powers = {}
    for row in rows:
        for c, d, r in row:
            if c:
                powers[r] = max(powers.get(r, 0), d+1)
    q = [1]
    for r, e in sorted(powers.items()):
        for _ in range(e):
            q = mul(q, [1]+[0]*(p-1)+[-r])
    s = [term(rows, n) for n in range(len(q)-1)]
    a = trim([sum(q[j]*s[i-j] for j in range(i+1)) for i in range(len(s))])
    return a, q


def verify(cert, order, c):
    # Backward coefficients: c[0]=1; sum c[i] s[n-i]=0 for n>=order.
    if not isinstance(order, int) or order < 0 or len(c) != order+1 or c[0] != 1:
        return False
    a, q = cert
    u, rem = divrem(mul(a, c), q)
    return not rem and len(u) <= order


def bm_steps(seq):
    # Exact Berlekamp-Massey over Q, minimal order on each observed prefix.
    c, b = [F(1)], [F(1)]
    L, m, delta = 0, 1, F(1)
    for n, x in enumerate(seq):
        c += [F(0)] * max(0, L+1-len(c))
        d = F(x) + sum(c[i]*seq[n-i] for i in range(1, L+1))
        if d == 0:
            m += 1
        else:
            old = c[:]
            c += [F(0)] * max(0, len(b)+m-len(c))
            for i, v in enumerate(b):
                c[i+m] -= d/delta*v
            if 2*L <= n:
                L, b, delta, m = n+1-L, old, d, 1
            else:
                m += 1
        if n+1 in STAGES:
            yield L, tuple((c+[F(0)]*(L+1))[:L+1])


def make_rows(family, rng):
    p = rng.randint(2, 4)
    r, t = rng.sample([2, 3, 4, 5, 7], 2)
    def coeff():
        return rng.choice([i for i in range(-8, 9) if i])
    rows = []
    for j in range(p):
        if family == "poly":
            terms = [(coeff(), d, 1) for d in range(rng.randint(1, 3)+1)]
        elif family == "geom":
            terms = [(coeff(), 0, r)]
        elif family == "affine":
            terms = [(coeff(), 0, r), (coeff(), 0, 1)]
        elif family == "weighted_geom":
            terms = [(coeff(), 0, r), (coeff(), rng.randint(1, 2), r)]
        elif family == "two_geom":
            terms = [(coeff(), 0, r), (coeff(), 0, t)]
        elif family == "poly_geom":
            terms = [(coeff(), 1, 1), (coeff(), 0, 1), (coeff(), 0, r)]
        elif family == "phase_mixed_affine":
            terms = [(coeff(), 0, r if j%2 else t), (coeff(), 0, 1)]
        elif family == "phase_mixed_weighted":
            terms = [(coeff(), 1, r if j%2 else t), (coeff(), 0, r if j%2 else t), (coeff(), 0, 1)]
        else:
            raise ValueError(family)
        rows.append(sorted(terms))
    return rows


def make_tasks():
    seen = set()
    tasks = []
    for split, families in FAMILIES.items():
        for family in families:
            rng = random.Random("LTS-GYM-02/"+split+"/"+family)
            for _ in range(COUNTS[split]):
                while True:
                    rows = make_rows(family, rng)
                    ident = digest(rows)
                    if ident not in seen:
                        seen.add(ident)
                        break
                tasks.append((split, family, ident, rows))
    return tasks


def build():
    out = []
    for split, family, ident, rows in make_tasks():
        cert = generating_certificate(rows)
        seq = [term(rows, n) for n in range(CAP)]
        candidates = list(bm_steps(seq))
        labels = [verify(cert, L, c) for L, c in candidates]
        if not labels[-1]:
            raise AssertionError((family, ident, "full prefix failed"))
        if labels != sorted(labels):
            raise AssertionError("minimal valid recurrence should stay stable")
        # A targeted wrong recurrence must fail. The final c is an exact certificate.
        L, c = candidates[-1]
        bad = list(c)
        bad[-1] += 1
        if verify(cert, L, bad):
            raise AssertionError("mutation unexpectedly valid")
        features = []
        prev = None
        stable = 0
        for size, cand in zip(STAGES, candidates):
            order, coeffs = cand
            stable = stable + 1 if cand == prev else 0
            # Observable only: no family, hidden generating function, or oracle result.
            width = max(v.numerator.bit_length()+v.denominator.bit_length() for v in coeffs)
            features.append([size/CAP, order/CAP, order/size, min(width,128)/128,
                             min(stable,4)/4, (size-2*order)/CAP])
            prev = cand
        out.append({"split":split,"family":family,"id":ident,"rows":rows,"prefix":seq,
                    "order":L,"coefficients":[str(v) for v in c],"features":features,
                    "valid":labels,"stable": [i>0 and x==candidates[i-1] for i,x in enumerate(candidates)]})
    return out


def score(rows, indices):
    n = len(rows)
    return {"success":sum(r["valid"][i] for r,i in zip(rows,indices)),"n":n,
            "mean_terms":round(sum(STAGES[i] for i in indices)/n,4)}


def run(outdir=None):
    rows=build()
    receipt={"id":"LTS-GYM-02","tasks":len(rows),"splits":{},"certificate_checks":len(rows)*len(STAGES),
             "wrong_coefficient_mutations_rejected":len(rows),"lean_compiled":False,"llm_rollouts":0}
    for split in FAMILIES:
        group=[r for r in rows if r["split"]==split]
        receipt["splits"][split]={"families":list(FAMILIES[split]),"n":len(group),
            "fixed64":score(group,[len(STAGES)-1]*len(group)),
            "stable2":score(group,[next((i for i,v in enumerate(r["stable"]) if v),len(STAGES)-1) for r in group]),
            "oracle_lower_bound":score(group,[r["valid"].index(True) for r in group]),
            "max_minimal_order":max(r["order"] for r in group)}
    if outdir:
        outdir=Path(outdir);outdir.mkdir(parents=True,exist_ok=True)
        # Evaluator only: never mount this directory in solving agent or retrieval index.
        (outdir/"evaluator.jsonl").write_text("".join(canonical(r)+"\n" for r in rows))
        # Controller training export contains train only. The visible prefix is served incrementally.
        (outdir/"train_controller.jsonl").write_text("".join(canonical({k:r[k] for k in ("id","features","valid")})+"\n" for r in rows if r["split"]=="train"))
        receipt["dataset_sha256"]=hashlib.sha256((outdir/"evaluator.jsonl").read_bytes()).hexdigest()
        (outdir/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    print(json.dumps(run(args.out),indent=2))
