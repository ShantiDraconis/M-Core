import unittest
from SGD.Genesis.discover_associativity import discover_presentation
from SGD.Genesis.legi_algebra import irredundant_countermodels
class AlgebraGenesisTests(unittest.TestCase):
 def test_generated_equations_from_table(self):
  r=discover_presentation()
  self.assertEqual(r["generated_raw"],15);self.assertEqual(r["retained_count"],9)
  self.assertTrue(r["identical_to_lean_nine_up_to_scalar"])
 def test_exact_countermodel_each_omission(self):
  r=irredundant_countermodels()
  self.assertEqual(len(r),9)
  for x in r:
   self.assertEqual([k for k,v in x["residuals"].items() if v!="0"],[x["omitted"]])
