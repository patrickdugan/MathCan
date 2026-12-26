import concurrent.futures
from dataclasses import replace
import hashlib
import hmac
import sqlite3
import tempfile
import unittest
from pathlib import Path
from pqr_followup import Event
from decision_gate import DecisionAuthority, DecisionConflict, attest, Profile, Receipt, ProofGate

class OracleTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.path=Path(self.tmp.name)/'external.db'
        self.keys=tuple(hashlib.sha256(bytes([i])).hexdigest() for i in range(4))
        self.e=Event('price:BTCUSD:epoch42',('up','down'),self.keys,3,1)
        self.a=DecisionAuthority.initialize(self.path)
        self.a.enroll(self.keys[0])
        self.k=self.keys[0]
    def test_conflicting_outcome(self):
        m=self.a.decide(self.k,self.e,'up')
        self.assertEqual(DecisionAuthority(self.path).decide(self.k,self.e,'up'),m)
        with self.assertRaises(DecisionConflict):
            DecisionAuthority(self.path).decide(self.k,self.e,'down')
    def test_descriptor_change(self):
        self.a.decide(self.k,self.e,'up')
        e=replace(self.e,oracles=tuple(reversed(self.keys)))
        with self.assertRaises(DecisionConflict):self.a.decide(self.k,e,'up')
    def test_concurrent(self):
        def f(i):
            try:return DecisionAuthority(self.path).decide(self.k,self.e,['up','down'][i%2])
            except DecisionConflict:return None
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            rows=list(pool.map(f,range(80)))
        self.assertEqual(sum(x is not None for x in rows),40)
        self.assertEqual(len(set(x for x in rows if x is not None)),1)
    def test_missing_blocks_before_signing(self):
        calls=[]
        def sign(msg):calls.append(msg); return b'test'
        for a in (None,DecisionAuthority(self.path.with_name('missing'))):
            with self.assertRaises((DecisionConflict,sqlite3.Error)):
                attest(a,self.k,self.e,'up',sign,lambda *_:True)
        self.assertEqual(calls,[])
    def test_failed_sign_commits_decision(self):
        with self.assertRaises(ValueError):
            attest(self.a,self.k,self.e,'up',lambda _:b'x',lambda *_:False)
        with self.assertRaises(DecisionConflict):self.a.decide(self.k,self.e,'down')
    def test_unenrolled(self):
        with self.assertRaises(DecisionConflict):self.a.decide(self.keys[1],self.e,'up')
    def test_authority_rollback_negative_control(self):
        backup=self.path.with_name('backup.db')
        with sqlite3.connect(self.path) as src, sqlite3.connect(backup) as dst:src.backup(dst)
        self.a.decide(self.k,self.e,'up')
        self.assertEqual(DecisionAuthority(backup).decide(self.k,self.e,'down'),self.e.message('down'))

class ProofTests(unittest.TestCase):
    def setUp(self):
        self.p=Profile('transparent-stark','1'*40,'2'*64,'3'*64,'4'*64,128)
        self.claim='5'*64
        self.calls=[]
        # Fixture only. A real route must invoke an audited cryptographic
        # verifier; these synthetic bytes are not a STARK proof.
        def v(p,c,s):
            self.calls.append((p,c))
            return hmac.compare_digest(s,hashlib.sha256((p.id()+c).encode()).digest())
        self.g=ProofGate([(self.p,v)])
        self.r=Receipt(self.p.id(),self.p.kind,self.claim,hashlib.sha256((self.p.id()+self.claim).encode()).digest())
    def test_deny_default(self):
        self.assertFalse(ProofGate().accepts(self.claim,self.r))
    def test_valid_exact_route(self):
        self.assertTrue(self.g.accepts(self.claim,self.r))
        self.assertEqual(self.calls,[(self.p,self.claim)])
    def test_reject_mutations(self):
        for bad in [replace(self.r,kind='groth16'),replace(self.r,kind='nova'),replace(self.r,claim_digest='6'*64),replace(self.r,profile_id='7'*64),replace(self.r,proof=b''),replace(self.r,proof=b'x'*129)]:
            self.assertFalse(self.g.accepts(self.claim,bad))
        self.assertEqual(self.calls,[])
        self.assertFalse(self.g.accepts(self.claim,replace(self.r,proof=b'bad')))
        # Matching metadata cannot rescue a proof for a different statement.
        self.assertFalse(self.g.accepts('6'*64,replace(self.r,claim_digest='6'*64)))
    def test_immutable_route_and_exceptions(self):
        with self.assertRaises(TypeError):self.g._routes['8'*64]=None
        def fail(*_):raise RuntimeError('backend failed')
        self.assertFalse(ProofGate([(self.p,fail)]).accepts(self.claim,self.r))
        self.assertFalse(ProofGate([(self.p,lambda *_:1)]).accepts(self.claim,self.r))
    def test_unsupported_profile(self):
        with self.assertRaises(ValueError):replace(self.p,kind='groth16')
        with self.assertRaises(ValueError):replace(self.p,verifier_digest='0'*64)
        with self.assertRaises(ValueError):ProofGate([(self.p,lambda *_:True),(self.p,lambda *_:True)])

if __name__=='__main__':unittest.main()
