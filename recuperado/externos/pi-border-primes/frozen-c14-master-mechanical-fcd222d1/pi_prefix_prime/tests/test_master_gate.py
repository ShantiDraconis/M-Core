import unittest
from pi_prefix_prime.master_gate import certify_master
def stages(cls='MECHANICAL_GREEN'):
 return [{'stage':f'C{i}','status':'SKIPPED_OPTIONAL' if i==11 else 'GREEN','classification':'OPTIONAL_NOT_PROVIDED' if i==11 else cls,'evidence_sha256':format(i+1,'064x')} for i in range(15)]
class C14(unittest.TestCase):
 def test_mechanical_master_green_but_not_factual(self):
  r=certify_master(stages(),'MECHANICAL');self.assertEqual(r['classification'],'MECHANICAL_CHAIN_VERIFIED');self.assertFalse(r['is_factual_pi314t_result'])
 def test_mechanical_cannot_enter_factual_profile(self):
  with self.assertRaises(ValueError):certify_master(stages(),'FACTUAL')
 def test_factual_profile(self):
  r=certify_master(stages('FACTUAL_GREEN'),'FACTUAL');self.assertTrue(r['is_factual_pi314t_result'])
 def test_missing_stage_rejected(self):
  with self.assertRaises(ValueError):certify_master(stages()[:-1],'MECHANICAL')
 def test_duplicate_stage_rejected(self):
  q=stages();q[-1]=dict(q[0])
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
 def test_non_green_required_stage_rejected(self):
  q=stages();q[8]=dict(q[8]);q[8]['status']='RED'
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
 def test_bad_digest_rejected(self):
  q=stages();q[3]=dict(q[3]);q[3]['evidence_sha256']='bad'
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
if __name__=='__main__':unittest.main()
