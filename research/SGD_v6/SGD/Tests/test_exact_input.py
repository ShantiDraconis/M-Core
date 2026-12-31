import unittest
from SGD.Engines.parameter_engine import solve_affine
from SGD.Engines.operator_genesis import matrix
from SGD.Engines.residual_engine import residual_vector
class ExactInputTests(unittest.TestCase):
 def test_raw_float_rejected(self):
  for f in [lambda:solve_affine([[0.1]],[1]),lambda:matrix([[0.1]]),lambda:residual_vector([0.1])]:
   with self.assertRaises(TypeError):f()
