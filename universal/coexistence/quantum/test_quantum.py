import unittest
import numpy as np
from itertools import product
from quantum_core import *

class QuantumTests(unittest.TestCase):
    def test_bell(self):
        r=density(BELL)
        self.assertTrue(validate_density(r))
        self.assertEqual(schmidt_rank(BELL),2)
        np.testing.assert_allclose(partial_trace_b(r),I/2)
        self.assertAlmostEqual(negativity(r),.5)
        self.assertAlmostEqual(chsh(r),2*np.sqrt(2))
    def test_product(self):
        r=density(PRODUCT)
        self.assertEqual(schmidt_rank(PRODUCT),1)
        self.assertAlmostEqual(negativity(r),0)
        self.assertLessEqual(abs(chsh(r)),2)
    def test_classical_counterexample(self):
        r=classical_mix()
        self.assertAlmostEqual(negativity(r),0)
        self.assertEqual(relation(r,Z,Z),relation(density(BELL),Z,Z))
        self.assertNotEqual(relation(r,X,X),relation(density(BELL),X,X))
    def test_no_signaling(self):
        r=density(BELL)
        for a in (Z,X):
            p,q=probabilities(r,a,B0),probabilities(r,a,B1)
            np.testing.assert_allclose(p.sum(axis=1),q.sum(axis=1))
            self.assertAlmostEqual(p.sum(),1)
            self.assertGreaterEqual(p.min(),-1e-10)
        for b in (B0,B1):
            np.testing.assert_allclose(probabilities(r,Z,b).sum(axis=0),probabilities(r,X,b).sum(axis=0))
    def test_local_bound(self):
        for a0,a1,b0,b1 in product((-1,1),repeat=4):
            self.assertLessEqual(abs(a0*(b0+b1)+a1*(b0-b1)),2)
    def test_coexistence_not_entanglement(self):
        self.assertEqual(relation(density(BELL),Z,X),'C')
        self.assertEqual(relation(density(PRODUCT),Z,X),'C')
    def test_noise_threshold(self):
        for v in (0,.25,1/3,.5,.75,1):
            r=v*density(BELL)+(1-v)*np.eye(4)/4
            self.assertTrue(validate_density(r))
            self.assertAlmostEqual(negativity(r),max(0,(3*v-1)/4))
            self.assertAlmostEqual(chsh(r),2*np.sqrt(2)*v)
if __name__=='__main__':
    unittest.main()
