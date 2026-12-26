"""Synthetic CLI-level signing benchmark, with mutation rejection."""
import json
from pathlib import Path
from statistics import median
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
from time import perf_counter

ALGOS = ('ML-DSA-44','SLH-DSA-SHA2-128s','SLH-DSA-SHA2-192s','SLH-DSA-SHA2-256s')
def cmd(*args, ok=True):
    start=perf_counter()
    p=run(['openssl',*args],stdout=PIPE,stderr=PIPE)
    dt=perf_counter()-start
    if ok and p.returncode: raise RuntimeError(p.stderr.decode())
    return dt,p

def bench(reps=5):
    if reps<1: raise ValueError('reps')
    out={'openssl':cmd('version')[1].stdout.decode().strip(),'reps':reps,'scope':'CLI wall time including process startup; synthetic keys only','results':{}}
    with TemporaryDirectory() as d:
        root=Path(d); msg=root/'msg'; bad=root/'bad'; key=root/'key.pem'; pub=root/'pub.pem'; sig=root/'sig'
        msg.write_bytes(b'PQR synthetic message'); bad.write_bytes(b'PQR changed message')
        for algo in ALGOS:
            t,_=cmd('genpkey','-algorithm',algo,'-out',str(key))
            cmd('pkey','-in',str(key),'-pubout','-out',str(pub))
            st=[]; vt=[]
            for _ in range(reps):
                s,_=cmd('pkeyutl','-sign','-rawin','-inkey',str(key),'-in',str(msg),'-out',str(sig));st.append(s)
                v,_=cmd('pkeyutl','-verify','-rawin','-pubin','-inkey',str(pub),'-in',str(msg),'-sigfile',str(sig));vt.append(v)
            _,p=cmd('pkeyutl','-verify','-rawin','-pubin','-inkey',str(pub),'-in',str(bad),'-sigfile',str(sig),ok=False)
            if p.returncode==0: raise AssertionError('mutation accepted')
            out['results'][algo]={'bytes':sig.stat().st_size,'keygen_ms':round(t*1000,3),'sign_median_ms':round(median(st)*1000,3),'verify_median_ms':round(median(vt)*1000,3),'mutated_message_rejected':True}
    return out
if __name__=='__main__': print(json.dumps(bench(),indent=2))
