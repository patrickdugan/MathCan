import unittest
from fractions import Fraction as F
import random
import math
from .structured import Block, parameters, threshold, uniform_reach


def norm(v):
    return math.sqrt(sum(abs(z)**2 for z in v))


def difference(a,b):
    return norm([x-y for x,y in zip(a,b,strict=True)])


class Tests(unittest.TestCase):
    def test_thresholds(self):
        for tol,m,Q in [(F(1),3,222),(F(1,2),7,1182),(F(1,10),39,36510)]:
            p=threshold(tol)
            self.assertEqual((p['m'],p['dimension']),(m,Q))
            self.assertLess(p['split_error_upper'],tol)
            self.assertGreaterEqual(parameters(m-1)['split_error_upper'],tol)

    def test_similarity_and_carry(self):
        for m in (1,2,3):
            block=Block(m)
            r=random.Random(812+m)
            v=[complex(r.uniform(-1,1),r.uniform(-1,1)) for _ in range(3*block.D)]
            self.assertLess(difference(block.F(block.F(v),True),v),1e-10*norm(v))
            z=block.F(v,True)
            chain=[0j]*len(v)
            for k in range(len(v)-1):
                chain[k+1]=z[k]*(4*block.t*block.eps if k%3==2 else .5)
            self.assertLess(difference(block.S(v),block.F(chain)),1e-10*norm(v))
            self.assertLess(difference(block.S(block.S(block.S(v))),[block.eps*x for x in block.y(v)]),1e-10*norm(v))
            self.assertLessEqual(norm(block.S(v)),float(block.p['S_norm_upper'])*norm(v)+1e-10)

    def test_split_basis_and_random_vectors(self):
        for m in (1,3,7):
            block=Block(m)
            rng=random.Random(914+m)
            for index in (0,1,2,3,len(block.u)*3-4,len(block.u)*3-3,None):
                v=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) if index is None else complex(i==index) for i in range(3*block.D)]
                for plus,minus in ((1,1),(1,-1),(1,1j),(1,0),(0,1)):
                    g=block.split(v,plus,minus)
                    self.assertLessEqual(norm(g),norm(v)+1e-10)
                    self.assertLessEqual(difference(g,block.target(v,plus,minus)),float(block.p['split_error_upper'])*norm(v)+1e-10)

    def test_uniform_exponent(self):
        for m in (1,3,39):
            p=uniform_reach(m)
            self.assertLess(p['uniform_mu_log2_lower'],0)
            self.assertGreaterEqual(p['witness_degrees'][0],2)
            self.assertEqual(p['witness_degrees'][1],p['dimension']-1)

if __name__=='__main__':
    unittest.main()
