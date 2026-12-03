import unittest
from fractions import Fraction as F

from .sharp import constants, verify_constants, sharp_receipt, improved_parameters
from research.isp11.normalized import delayed_boundary_pair, propose, verify


class SharpConvolutionTests(unittest.TestCase):
    def test_constants_exact(self):
        self.assertTrue(verify_constants())
        c=constants()
        self.assertEqual(c["binomial_square_sum"],924)
        self.assertEqual(c["unweighted_factor_lower"],F(167,2278))
        self.assertGreater(c["denominator"],2**76)

    def test_extremal_identity(self):
        for t in (F(1,2),F(1,3),F(1,8),F(1,2**80)):
            row=sharp_receipt(t)
            self.assertTrue(all(row["checks"].values()))
            self.assertEqual(row["maximum_truncated_coefficient"],t**14/4)

    def test_exact_sharpness_ratio(self):
        # Any lower bound proportional to h^p, p<14, fails along this family.
        for p in (0,1,7,13):
            t=F(1,2**20)
            value=sharp_receipt(t)["maximum_truncated_coefficient"]/t**p
            half=sharp_receipt(t/2)["maximum_truncated_coefficient"]/(t/2)**p
            self.assertEqual(half/value,F(1,2**(14-p)))

    def test_updated_exponents(self):
        for m,L in ((1,231),(3,315),(7,385),(39,525),(401,707),(1_000_000,1337)):
            p=improved_parameters(m)
            self.assertEqual(p["rational_exponent"],L)
            self.assertEqual(p["algebraic_exponent"],L-2)
            self.assertEqual(p["saved_bits"],129)

    def test_delayed_pairs_under_new_bound(self):
        for m in (1,3,39,1_000_000):
            v,w=delayed_boundary_pair(m)
            receipt=verify(m,v,w,propose(m,v,w))
            self.assertTrue(receipt["accepted"])
            self.assertGreaterEqual(F(receipt["pairing_real"]),F(1,2**improved_parameters(m)["rational_exponent"]))

if __name__=="__main__":
    unittest.main()
