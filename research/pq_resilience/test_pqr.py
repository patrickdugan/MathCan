import unittest
from fractions import Fraction
from itertools import product
from pqr import *

class PQR(unittest.TestCase):
    def test_sample(self):
        for n,a,b in product(range(2,10),range(5),range(5)):
            self.assertEqual(sample_gate(n,a,b)['count_ok'],a>=b)
        self.assertFalse(sample_gate(2,3,3,Fraction(1,10))['error_bound_ok'])
    def test_dependencies(self):
        self.assertEqual(affected({'mlwe_key_recovery'}),['ml_kem'])
        self.assertEqual(affected({'curve_wrapper_break'}),['curve_wrapped_stark'])
    def test_hybrid(self):
        for e,h in product((False,True),repeat=2):
            failed={k for k,v in [('ec',e),('hash',h)] if v}
            self.assertEqual(attackable([['ec','hash']],failed),e and h)
            self.assertEqual(attackable([['ec','hash'],['ec']],failed),e)
        with self.assertRaises(ValueError): attackable([[]],set())
    def test_capacity(self):
        for v in capacities().values():
            c,w=v['max_per_block'],v['assumed_weight']
            self.assertLessEqual(c*w,4_000_000); self.assertGreater((c+1)*w,4_000_000)
    def test_wallet(self):
        self.assertIsNone(wallet_search(True)['reuse_witness'])
        self.assertIsNotNone(wallet_search(False)['reuse_witness'])
    def test_settlement(self):
        for t,p,r,s in product(range(3),(False,True),(False,True),(False,True)):
            v=settle(t,1,p,r,s)
            self.assertEqual(v=='redeem',t<1 and p and r)
            self.assertEqual(v=='refund',t>=1 and s)
    def test_migration(self):
        for n,c,f in product(range(10),range(5),range(5)):
            trace=migrate(n,5,f,c,1)
            self.assertEqual(trace[-1]['remaining'],max(0,n-5*c))
            self.assertEqual(trace[-1]['ever_exposed'],max(0,n-f*c))
if __name__=='__main__': unittest.main()
