import unittest
from SGD.Problems.beal import prime_filter,precision_filter,strict_search,exact_residual
class BealTests(unittest.TestCase):
 def test_exact_known_strict_witness(self):
  t=(2,7,57,3,5,7)
  self.assertTrue(prime_filter(*t))
  self.assertFalse(precision_filter(*t))
  self.assertNotEqual(exact_residual(*t),0)
 def test_discover_finite_filter_separation(self):
  t=strict_search(8,60,(3,5,7))
  self.assertIsNotNone(t)
  self.assertTrue(prime_filter(*t));self.assertFalse(precision_filter(*t))
