"""Bounded matrix-free vector replay. The norm bounds are analytic, not sampled norms."""
import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path
import random
import resource
import time
from .structured import Block, threshold, uniform_reach


def run():
    rows=[]
    for tolerance in (F(1), F(1,2), F(1,10)):
        p=threshold(tolerance)
        block=Block(p['m'])
        n=p['dimension']
        rng=random.Random(722+p['m'])
        vectors=[]
        for kind in ('first','last','random'):
            v=([complex(i==0) for i in range(n)] if kind=='first' else
               [complex(i==n-3) for i in range(n)] if kind=='last' else
               [complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in range(n)])
            norm=math.sqrt(sum(abs(z)**2 for z in v))
            v=[z/norm for z in v]
            for plus,minus in ((1,1),(1,-1),(1,1j)):
                g=block.split(v,plus,minus)
                target=block.target(v,plus,minus)
                error=math.sqrt(sum(abs(a-b)**2 for a,b in zip(g,target,strict=True)))
                gnorm=math.sqrt(sum(abs(a)**2 for a in g))
                if error>float(p['split_error_upper'])+1e-10 or gnorm>1+1e-10:
                    raise AssertionError('vector replay outside analytic bound')
                vectors.append({'vector':kind,'plus':str(plus),'minus':str(minus),'error':error,'output_norm':gnorm})
        rows.append({'strict_tolerance':str(tolerance), 'parameters':{k:str(v) if isinstance(v,F) else v for k,v in p.items()},
                     'uniform_reach':uniform_reach(p['m']), 'dense_matrix_bytes':16*n*n,
                     'vector_replays':vectors})
    return {'schema':'isp09.v1','scope':'finite structured numerical vector replay and exact parameter arithmetic',
            'rows':rows,'dense_matrices_allocated':0,'trained_checkpoints':0}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(20,20))
    start=time.monotonic()
    receipt=run()
    receipt['seconds']=time.monotonic()-start
    receipt['peak_rss_mib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as f:
        json.dump(receipt,f,indent=2,allow_nan=False)
    print(json.dumps({'seconds':receipt['seconds'],'peak_rss_mib':receipt['peak_rss_mib'],
                      'rows':[(r['parameters']['dimension'],max(v['error'] for v in r['vector_replays'])) for r in receipt['rows']]}))

if __name__=='__main__':
    main()
