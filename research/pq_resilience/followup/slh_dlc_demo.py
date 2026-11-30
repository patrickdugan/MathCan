"""Actual SLH-DSA oracle certificates; ideal covenant only, no Bitcoin spend."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, hashlib, json, time
from pqr_followup import Event, Contract


def openssl(*args, data=None, check=True):
    return subprocess.run(['openssl',*map(str,args)],input=data,capture_output=True,check=check)


def demo():
    with TemporaryDirectory() as td:
        root=Path(td); keys={}; signing={}
        for i in range(4):
            sk=root/f'sk{i}.pem'; pk=root/f'pk{i}.der'
            openssl('genpkey','-algorithm','SLH-DSA-SHA2-128s','-out',sk)
            openssl('pkey','-in',sk,'-pubout','-outform','DER','-out',pk)
            fp=hashlib.sha256(pk.read_bytes()).hexdigest(); keys[fp]=pk; signing[fp]=sk
        e=Event('pqr:synthetic-price',('up','down'),tuple(keys),3,1)
        c=Contract('test','synthetic:0',e,100,1000,(('up',800,190,10),('down',190,800,10)),(495,495,10),('alice','bob'))
        cert={}; msg=root/'msg'; sig=root/'sig'; msg.write_bytes(e.message('up'))
        start=time.perf_counter()
        for k in list(keys)[:3]:
            openssl('pkeyutl','-sign','-rawin','-inkey',signing[k],'-in',msg,'-out',sig)
            cert[k]=sig.read_bytes()
        sign_ms=(time.perf_counter()-start)*1000
        def verify(k,m,s):
            if len(s)!=7856:return False
            msg.write_bytes(m); sig.write_bytes(s)
            return openssl('pkeyutl','-verify','-rawin','-pubin','-keyform','DER','-inkey',keys[k],'-in',msg,'-sigfile',sig,check=False).returncode==0
        start=time.perf_counter(); valid=c.accepts(99,c.transaction('up'),'up',cert,verify); verify_ms=(time.perf_counter()-start)*1000
        changed=dict(cert); k=next(iter(changed)); changed[k]=bytes([changed[k][0]^1])+changed[k][1:]
        results={'valid':valid,'wrong_outcome_rejected':not c.accepts(99,c.transaction('down'),'down',cert,verify),'mutation_rejected':not c.accepts(99,c.transaction('up'),'up',changed,verify),'insufficient_quorum_rejected':not c.accepts(99,c.transaction('up'),'up',dict(list(cert.items())[:2]),verify),'timeout_refund_accepted':c.accepts(100,c.transaction(None),None,{},verify)}
        assert all(results.values()), results
        return {'openssl':openssl('version').stdout.decode().strip(),'algorithm':'SLH-DSA-SHA2-128s','n':4,'q':3,'f':1,'certificate_signature_bytes':sum(map(len,cert.values())),'sign_ms_total':round(sign_ms,3),'verify_ms_total':round(verify_ms,3),'results':results,'scope':'CLI wall clock, synthetic keys, ideal covenant; no consensus or deployment'}

if __name__=='__main__':print(json.dumps(demo(),indent=2))
