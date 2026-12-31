import tempfile,unittest,json
from pathlib import Path
from SGD.Engines.learning_engine import integrate_generated_certificate
from SGD.Engines.certification import reusable_certificate
from SGD.Engines.refutation_engine import finite_identity_counterexample
from SGD.Engines.law_genesis import candidate_conservation_laws
from SGD.Engines.spectral_engine import finite_measure
from fractions import Fraction as F
class LearningTests(unittest.TestCase):
 def test_forged_metadata_not_learned(self):
  with tempfile.TemporaryDirectory() as d:
   p=Path(d); fake={"module":"x","status":"KERNEL_OK_GENERATED_TRANSPORT","compile_exit":0,"leanchecker_exit":0,"axiom_audit_pass":True,"terminal_discharge":False,"source_sha256":"a"*64}
   integrate_generated_certificate(fake,p/"known.jsonl",p/"invest.jsonl")
   self.assertFalse((p/"known.jsonl").exists())
   self.assertTrue((p/"invest.jsonl").exists())
 def test_cache_requires_exact_pin(self):
  with tempfile.TemporaryDirectory() as d:
   self.assertIsNone(reusable_certificate(Path(d)/"x.lean","x",Path(d),""))
 def test_exact_refutation(self):
  r=finite_identity_counterexample(lambda x:x*x,lambda x:x,[0,1,2])
  self.assertEqual(r["input"],2)
 def test_generate_invariant(self):
  p=candidate_conservation_laws([[0,1],[1,0]])
  self.assertEqual(p[0]["coefficients"],(F(1),F(1)))
 def test_spectral_empty_not_fake_gap(self):
  self.assertIsNone(finite_measure([(1,0)])["support_inf"])
  self.assertEqual(finite_measure([(2,3),(1,1)])["support_inf"],F(1))
