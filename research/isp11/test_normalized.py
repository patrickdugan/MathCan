import unittest
from fractions import Fraction as F
from random import Random

from research.isp09.structured import Block, uniform_reach
from .normalized import (G, ONE, ZERO, ab, parameters, pairings, propose, verify,
                         apply, delayed_boundary_pair, norm2, PHASES)


class NormalizedReachTests(unittest.TestCase):
    def test_new_exponents(self):
        for m,Q,L in ((1,30,358),(3,222,442),(7,1182,512),(39,36510,652)):
            p=parameters(m)
            self.assertEqual((p["dimension"],p["algebraic_phase_exponent"]),(Q,L))
            self.assertEqual(p["rational_phase_exponent"],L+2)
            self.assertLess(L+2,-uniform_reach(m)["uniform_mu_log2_lower"])

    def test_closed_form_prefix_matches_original_loop(self):
        for m in (1,3,7):
            block=Block(m)
            for j in range(block.D):
                a,b=ab(m,j)
                self.assertAlmostEqual(complex(float(a.re),float(a.im)),block.a[j],places=9)
                self.assertAlmostEqual(complex(float(b.re),float(b.im)),block.b[j],places=7)

    def test_delayed_pair_requires_all_thirteen_degrees(self):
        for m in (1,3,7,39,1_000_000):
            v,w=delayed_boundary_pair(m)
            p=parameters(m)
            values=pairings(m,v,w)
            self.assertNotEqual(values[p["degree_min"]],ZERO)
            self.assertTrue(all(z==ZERO for k,z in values.items() if k>p["degree_min"]))
            candidate=propose(m,v,w)
            self.assertEqual(candidate["degree"],p["degree_min"])
            self.assertTrue(verify(m,v,w,candidate)["accepted"])
            self.assertFalse(verify(m,v,w,{"degree":p["degree_min"]+1,"phase":"+1"})["accepted"])

    def test_exact_pairing_matches_independent_physical_replay(self):
        rng=Random(114)
        for m in (1,3,39):
            Q=parameters(m)["dimension"]
            v={0:ONE};w={Q-1:ONE}
            for j in range(1,17):
                v[j]=G(F(rng.randint(-2,2),16),F(rng.randint(-2,2),16))
                w[Q-1-j]=G(F(rng.randint(-2,2),16),F(rng.randint(-2,2),16))
            for k,z in pairings(m,v,w).items():
                for phase,unit in PHASES.items():
                    output=apply(m,v,k,phase)
                    replay=sum((x*w.get(i,ZERO).conj() for i,x in output.items()),ZERO)
                    self.assertEqual(replay,z*unit)
                    self.assertLessEqual(norm2(output),norm2(v))
            self.assertTrue(verify(m,v,w,propose(m,v,w))["accepted"])

    def test_against_original_unscaled_operator(self):
        m=1
        block=Block(m)
        p=parameters(m)
        Q=p["dimension"]
        v={0:ONE,2:G(0,F(1,4)),4:G(F(-1,8),F(1,8)),6:G(F(1,8))}
        raw=[complex(float(v.get(i,ZERO).re),float(v.get(i,ZERO).im)) for i in range(Q)]
        for k in range(1,Q):
            raw=block.S(raw)
            if k>=p["degree_min"]:
                norm=float(p["condition_upper"]*p["cycle_product"]**(k//3)*p["beta"]**(k%3))
                reference=[x/norm for x in raw]
                output=apply(m,v,k,"+1")
                exact=[complex(float(output.get(i,ZERO).re),float(output.get(i,ZERO).im)) for i in range(Q)]
                # Repeated original-coordinate propagation is a diagnostic,
                # with cancellation and roundoff; exact replays above are separate.
                self.assertLess(max(abs(a-b) for a,b in zip(reference,exact)),1e-7)

    def test_invalid_inputs_and_forged_certificate(self):
        Q=parameters(3)["dimension"]
        v,w={0:ONE},{Q-1:ONE}
        p=propose(3,v,w)
        self.assertFalse(verify(3,v,w,{**p,"accepted":True})["accepted"])
        self.assertFalse(verify(3,v,w,{**p,"phase":[]})["accepted"])
        with self.assertRaises(ValueError):
            propose(3,{0:G(3)},w)
        with self.assertRaises(ValueError):
            propose(3,{4:ONE},w)
        with self.assertRaises(ValueError):
            propose(3,v,{Q:ONE})
        with self.assertRaises(ValueError):
            parameters(True)


if __name__=="__main__":
    unittest.main()
