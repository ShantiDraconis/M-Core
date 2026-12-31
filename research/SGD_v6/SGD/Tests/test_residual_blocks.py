import unittest
from fractions import Fraction as F
from SGD.Engines.residual_engine import block_dissipation,weighted_contraction
class ResidualBlockTests(unittest.TestCase):
 def test_exact_positive_block(self):
  r=block_dissipation(F(12),[F(1,4),F(1,3),F(1,2)],[0,2,3])
  self.assertEqual(r["defects"][-1],F(3))
  self.assertEqual(r["block_capture"],[F(7,12),F(1,2)])
  self.assertGreaterEqual(r["rational_upper"][-1],F(3))
 def test_weighted(self):
  r=weighted_contraction([[F(1,4),F(1,8)],[F(1,8),F(1,4)]],[1,1],[8,4],F(5,8))
  self.assertEqual(r["next_weighted"],F(9,2))
  self.assertEqual(r["upper"],F(9,2))
 def test_no_invalid_contraction(self):
  with self.assertRaises(ValueError):weighted_contraction([[1]], [1],[1],F(1,2))
