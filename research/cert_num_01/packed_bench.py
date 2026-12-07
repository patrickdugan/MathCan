"""CPU-only independent signed packed dot-product reference; not FloatLib."""
import json, random, time, resource, sys


def measure(n):
    rng = random.Random(20261207 + n)
    a = [rng.randint(-1000, 1000) for _ in range(n)]
    b = [rng.randint(-1000, 1000) for _ in range(n)]
    M = max(map(abs, a+b))
    w = max(1, ((4*n*M*M).bit_length()+7)//8)
    def pack(v):
        return int.from_bytes(b''.join((x+M).to_bytes(w, 'little') for x in v), 'little')
    def trial():
        t = time.perf_counter_ns()
        expected = sum(x*y for x,y in zip(a,b,strict=True))
        t1 = time.perf_counter_ns()
        aa, bb = pack(a), pack(reversed(b))
        t2 = time.perf_counter_ns()
        digit = ((aa*bb) >> (8*w*(n-1))) & ((1 << (8*w))-1)
        out = digit - M*(sum(a)+sum(b))-n*M*M
        t3 = time.perf_counter_ns()
        assert out == expected
        return expected, t1-t, t2-t1, t3-t2
    runs = [trial() for _ in range(11)]
    med = lambda i: sorted(x[i] for x in runs)[5]
    return dict(n=n, dot=runs[0][0], lane_bits=8*w, scalar_ns=med(1), pack_ns=med(2), product_and_correction_ns=med(3), packed_total_ns=sorted(x[2]+x[3] for x in runs)[5], peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, repetitions=11)

if __name__ == '__main__':
    cap = 6*1024**3
    resource.setrlimit(resource.RLIMIT_AS, (cap,cap))
    print(json.dumps(measure(int(sys.argv[1])),sort_keys=True))
