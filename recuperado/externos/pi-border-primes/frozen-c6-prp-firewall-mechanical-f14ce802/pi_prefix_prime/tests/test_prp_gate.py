import unittest
from pi_prefix_prime.prp_gate import validate_prp
D='a'*64
S={'schema':'pi-prefix-sieve-v2','status':'GREEN','candidate_positions':[10,20]}
P={'classification':'PROBABLE_PRIME_ONLY','algorithm':'BPSW+MR','implementation_version':'test-1','candidate_sha256':D,'result':'PROBABLE_PRIME'}
class PRPGate(unittest.TestCase):
 def test_prp_green_is_not_proof(self):
  r=validate_prp(10,S,P);self.assertEqual(r['status'],'GREEN');self.assertFalse(r['is_primality_proof']);self.assertEqual(r['classification'],'PROBABLE_PRIME_ONLY')
 def test_non_survivor_rejected(self):
  with self.assertRaises(ValueError):validate_prp(11,S,P)
 def test_proof_overclaim_rejected(self):
  q=dict(P);q['classification']='PROVED_PRIME'
  with self.assertRaises(ValueError):validate_prp(10,S,q)
 def test_missing_version_rejected(self):
  q=dict(P);q['implementation_version']=''
  with self.assertRaises(ValueError):validate_prp(10,S,q)
 def test_bad_digest_rejected(self):
  q=dict(P);q['candidate_sha256']='x'
  with self.assertRaises(ValueError):validate_prp(10,S,q)
 def test_composite_has_no_next_proof_stage(self):
  q=dict(P);q['result']='COMPOSITE';r=validate_prp(10,S,q);self.assertEqual(r['classification'],'COMPOSITE_WITNESS');self.assertIsNone(r['next_stage'])
if __name__=='__main__':unittest.main()
