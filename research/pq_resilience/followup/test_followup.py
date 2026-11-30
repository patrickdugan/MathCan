import concurrent.futures, hashlib, hmac, multiprocessing, os, sqlite3, tempfile, unittest
from pathlib import Path
from pqr_followup import Authority, Event, Contract, safe_sign


def die_after_reserve(path):
    Authority(path).reserve(b'key')
    os._exit(17)


class FakeBackend:
    """Interface oracle only, not a cryptographic implementation."""
    def shrincs_pubkey_from_seckey(self,secret): return secret
    def shrincs_sign(self,m,c,s,i,r): return (i,m,c)
    def shrincs_verify(self,m,sig,c,p): return sig[1:]==(m,c)


class Persistence(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.path=Path(self.tmp.name)/'authority.db'
        self.a=Authority.initialize(self.path); self.a.provision(b'key',64)
    def test_concurrent(self):
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            slots=list(pool.map(lambda _:Authority(self.path).reserve(b'key'),range(80)))
        self.assertEqual(sorted(i for i in slots if i is not None),list(range(64)))
        self.assertEqual(slots.count(None),16)
    def test_process_death(self):
        proc=multiprocessing.Process(target=die_after_reserve,args=(self.path,))
        proc.start();proc.join(10)
        self.assertEqual(proc.exitcode,17); self.assertEqual(self.a.reserve(b'key'),1)
    def test_missing_and_clone(self):
        b=FakeBackend()
        self.assertEqual(safe_sign(self.a,b,b'key',b'key',b'a',b'c')[0],0)
        self.assertEqual(safe_sign(Authority(self.path),b,b'key',b'key',b'b',b'c')[0],1)
        self.assertIsNone(safe_sign(Authority(self.path.with_name('missing')),b,b'key',b'key',b'c',b'c')[0])
        self.assertIsNone(safe_sign(self.a,b,b'unknown',b'unknown',b'c',b'c')[0])
        with self.assertRaises(ValueError):safe_sign(self.a,b,b'key',b'wrong',b'a',b'c')
        with self.assertRaises(sqlite3.IntegrityError):self.a.provision(b'key',64)
    def test_rollback_negative_control(self):
        backup=Path(self.tmp.name)/'backup.db'
        with sqlite3.connect(self.path) as src,sqlite3.connect(backup) as dst:src.backup(dst)
        self.assertEqual(self.a.reserve(b'key'),0)
        # If the authority itself is forked, the exact slot is reused.
        self.assertEqual(Authority(backup).reserve(b'key'),0)
    def test_failed_sign_burns(self):
        b=FakeBackend(); b.shrincs_sign=lambda *args: None
        with self.assertRaises(RuntimeError):safe_sign(self.a,b,b'key',b'key',b'a',b'c')
        self.assertEqual(self.a.reserve(b'key'),1)


class Settlement(unittest.TestCase):
    def setUp(self):
        self.keys={hashlib.sha256(bytes([i])).hexdigest():bytes([i]) for i in range(4)}
        self.e=Event('price:1',('up','down'),tuple(self.keys),3,1)
        self.c=Contract('test','fund:0',self.e,100,1000,(('up',800,190,10),('down',190,800,10)),(495,495,10),('alice','bob'))
    def sign(self,outcome):
        return {k:hmac.digest(v,self.e.message(outcome),'sha256') for k,v in list(self.keys.items())[:3]}
    def verify(self,k,m,s):return hmac.compare_digest(hmac.digest(self.keys[k],m,'sha256'),s)
    def test_valid_and_mutations(self):
        c=self.c; cert=self.sign('up'); tx=c.transaction('up')
        self.assertTrue(c.accepts(99,tx,'up',cert,self.verify))
        self.assertFalse(c.accepts(99,c.transaction('down'),'down',cert,self.verify))
        self.assertFalse(c.accepts(99,('other',*tx[1:]),'up',cert,self.verify))
        self.assertFalse(c.accepts(99,tx,'up',dict(list(cert.items())[:2]),self.verify))
        self.assertFalse(c.accepts(100,tx,'up',cert,self.verify))
        self.assertTrue(c.accepts(100,c.transaction(None),None,{},self.verify))
        self.assertFalse(c.accepts(99,c.transaction(None),None,{},self.verify))
    def test_quorum_intersection(self):
        from itertools import combinations
        quorums=list(map(set,combinations(self.keys,3)))
        self.assertTrue(all(len(a&b)>1 for a in quorums for b in quorums))
        with self.assertRaises(ValueError):Event('price:1',('up','down'),tuple(self.keys),2,1)
    def test_conservation(self):
        c=self.c
        with self.assertRaises(ValueError):Contract(c.chain,c.outpoint,c.event,c.timeout,c.value,c.payouts,(495,495,11),c.destinations)

if __name__=='__main__':unittest.main()
