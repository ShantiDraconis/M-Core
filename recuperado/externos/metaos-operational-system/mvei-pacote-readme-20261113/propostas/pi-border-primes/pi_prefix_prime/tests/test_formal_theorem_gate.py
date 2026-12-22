import unittest
from pi_prefix_prime.formal_theorem_gate import formal_theorem_status
D='a'*64;P='b'*64;X='c'*64;M='d'*64;S='e'*64
C={'schema':'pi-prefix-independent-reproduction-v2','status':'GREEN','classification':'INDEPENDENT_REPRODUCTION_VERIFIED','is_primality_proof':True,'candidate_position':5,'candidate_sha256':D,'proof_sha256':P,'prefix_sha256':X,'manifest_digest':M,'c5_survivor_event_sha256':S}
F={'candidate_sha256':D,'source_sha256':'f'*64,'environment_sha256':'1'*64,'kernel':'Lean','kernel_version':'4.x','theorem_name':'piPrefixPrime','axiom_free':True,'placeholder_free':True,'compiled':True}
class C11(unittest.TestCase):
 def test_absence_is_optional(self):
  r=formal_theorem_status(C,None);self.assertEqual(r['status'],'SKIPPED_OPTIONAL');self.assertEqual(r['schema'],'pi-prefix-formal-theorem-v2');self.assertEqual(r['manifest_digest'],M)
 def test_valid_formal_attachment(self):
  r=formal_theorem_status(C,F);self.assertEqual(r['classification'],'OPTIONAL_FORMAL_THEOREM_VERIFIED')
 def test_old_c10_rejected(self):
  q=dict(C);q['schema']='pi-prefix-independent-reproduction-v1'
  with self.assertRaises(ValueError):formal_theorem_status(q,None)
 def test_axiom_rejected(self):
  q=dict(F);q['axiom_free']=False
  with self.assertRaises(ValueError):formal_theorem_status(C,q)
 def test_placeholder_rejected(self):
  q=dict(F);q['placeholder_free']=False
  with self.assertRaises(ValueError):formal_theorem_status(C,q)
 def test_candidate_mismatch_rejected(self):
  q=dict(F);q['candidate_sha256']='2'*64
  with self.assertRaises(ValueError):formal_theorem_status(C,q)
if __name__=='__main__':unittest.main()
