"""Benchmark the exact pinned SHRINCS BIP executable specification.

No real keys. Reference timings are NOT optimized implementation timings.
"""
import argparse, hashlib, importlib.util, json, platform, sys, tempfile, time
from pathlib import Path
from pqr_followup import Authority, safe_sign

PIN = 'fdf8a5be0dcc5e19806b4b4b04a1a0e4b212ebd6'
BLOB = '4081dcd0114617f4d8ce3857dbb37067fa1adff9'

def load(source):
    raw=Path(source).read_bytes()
    got=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    if got!=BLOB: raise RuntimeError('reference source pin mismatch: '+got)
    spec=importlib.util.spec_from_file_location('shrincs_pinned',source)
    module=importlib.util.module_from_spec(spec); sys.modules[spec.name]=module
    spec.loader.exec_module(module)
    return module

def timed(fn,*args):
    start=time.perf_counter()
    result=fn(*args)
    return result,round((time.perf_counter()-start)*1000,3)

def run(source):
    m=load(source); rows=[]
    # Small, explicitly declared tree profiles. Each key is new; each primary
    # slot is consumed exactly once; no reuse across benchmark messages.
    with tempfile.TemporaryDirectory() as d:
        a=Authority.initialize(Path(d)/'counter.db')
        for shape,depth,capacity in [(m.FXMSS_SHAPE_UNBALANCED,4,5),(m.FXMSS_SHAPE_BALANCED,2,4)]:
            seed=hashlib.sha384(b'PQR reference synthetic seed'+bytes([shape,depth])).digest()
            (sk,pk),kg=timed(m.shrincs_keygen,seed,bytes([shape,depth]))
            assert m.shrincs_pubkey_from_seckey(sk)==pk
            a.provision(pk,capacity)
            for index in range(capacity):
                slot,reserve_ms=timed(a.reserve,pk)
                assert slot==index and m.shrincs_sf_leaf_select(sk[64:66],slot) is not None
                msg=b'PQR fixture '+bytes([shape,index]); ctx=b'PQR-reference-v1'
                sig,sign_ms=timed(m.shrincs_sign,msg,ctx,sk,slot,None)
                assert sig is not None and sig[0]!=m.FXMSS_HEIGHT
                valid,verify_ms=timed(m.shrincs_verify,msg,sig,ctx,pk)
                assert valid and not m.shrincs_verify(msg+b'!',sig,ctx,pk)
                assert not m.shrincs_verify(msg,sig,ctx+b'!',pk)
                assert not m.shrincs_verify(msg,sig[:-1],ctx,pk)
                rows.append(dict(shape=shape,depth=depth,slot=slot,mode='primary',keygen_ms=kg,
                                 reserve_ms=reserve_ms,sign_ms=sign_ms,verify_ms=verify_ms,bytes=len(sig)))
            assert a.reserve(pk) is None
            # Actual fallback through the wrapper: exhaustion, then absent authority.
            for label,authority in [('exhausted',a),('missing',None)]:
                msg=b'PQR fallback '+label.encode(); ctx=b'PQR-reference-v1'
                sig,wrapper_ms=timed(safe_sign,authority,m,pk,sk,msg,ctx)
                assert sig[0]==m.FXMSS_HEIGHT and len(sig)==m.SHRINCS_SL_SIGNATURE_SIZE
                valid,verify_ms=timed(m.shrincs_verify,msg,sig,ctx,pk)
                assert valid and not m.shrincs_verify(msg+b'!',sig,ctx,pk)
                rows.append(dict(shape=shape,depth=depth,slot=None,mode=label,keygen_ms=kg,
                                 wrapper_sign_and_self_verify_ms=wrapper_ms,verify_ms=verify_ms,bytes=len(sig)))
    return dict(commit=PIN,blob=BLOB,python=platform.python_version(),platform=platform.platform(),
                rows=rows,scope='unoptimized Python reference, synthetic keys, one sample per slot; fallback wrapper includes self-verification')

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--source',required=True)
    print(json.dumps(run(p.parse_args().source),indent=2))
