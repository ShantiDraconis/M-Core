import unittest
from pi_prefix_prime.master_gate import certify_master
A='a'*64;B='b'*64;C='c'*64;D='d'*64;E='e'*64;F='f'*64
def obs(cls='MECHANICAL_GREEN'):
 return [
  {'obligation':'DATA_PREFIX','status':'GREEN','classification':cls,'evidence_sha256':A,'prefix_sha256':C,'manifest_digest':D},
  {'obligation':'PRIME_INDEPENDENCE','status':'GREEN','classification':cls,'evidence_sha256':B,'candidate_position':5,'candidate_sha256':E,'prefix_sha256':C,'manifest_digest':D},
  {'obligation':'MAXIMALITY_COVERAGE','status':'GREEN','classification':cls,'evidence_sha256':F,'candidate_position':5,'candidate_sha256':E,'prefix_sha256':C,'manifest_digest':D,'upper_bound':10,'covered_positions':5,'coverage_root_sha256':A}
 ]
class G11(unittest.TestCase):
 def test_mechanical_final_green_not_factual(self):
  r=certify_master(obs(),'MECHANICAL');self.assertEqual(r['classification'],'MECHANICAL_FINAL_CHAIN_VERIFIED');self.assertFalse(r['is_factual_pi314t_result']);self.assertEqual(len(r['obligations']),3)
 def test_mechanical_cannot_enter_factual(self):
  with self.assertRaises(ValueError):certify_master(obs(),'FACTUAL')
 def test_factual_profile(self):
  r=certify_master(obs('FACTUAL_GREEN'),'FACTUAL');self.assertTrue(r['is_factual_pi314t_result']);self.assertEqual(r['classification'],'FACTUAL_FINAL_CHAIN_VERIFIED')
 def test_missing_obligation_rejected(self):
  with self.assertRaises(ValueError):certify_master(obs()[:-1],'MECHANICAL')
 def test_binding_mismatch_rejected(self):
  q=obs();q[2]=dict(q[2]);q[2]['candidate_sha256']='1'*64
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
 def test_data_binding_mismatch_rejected(self):
  q=obs();q[0]=dict(q[0]);q[0]['prefix_sha256']='1'*64
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
 def test_coverage_cardinality_rejected(self):
  q=obs();q[2]=dict(q[2]);q[2]['covered_positions']=4
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
 def test_bad_evidence_digest_rejected(self):
  q=obs();q[1]=dict(q[1]);q[1]['evidence_sha256']='bad'
  with self.assertRaises(ValueError):certify_master(q,'MECHANICAL')
if __name__=='__main__':unittest.main()
