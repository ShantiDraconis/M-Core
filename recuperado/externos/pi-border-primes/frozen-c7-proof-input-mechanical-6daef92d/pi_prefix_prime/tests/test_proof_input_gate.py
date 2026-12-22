import unittest
from pi_prefix_prime.proof_input_gate import build_proof_input,integer_sha256
N='314159';POS=5
C={'schema':'pi-prefix-prp-certificate-v1','status':'GREEN','candidate_position':POS,'candidate_sha256':integer_sha256(N),'result':'PROBABLE_PRIME','classification':'PROBABLE_PRIME_ONLY','is_primality_proof':False}
class C7(unittest.TestCase):
 def test_valid_input_is_not_proof(self):
  r=build_proof_input(POS,N,C,'ECPP','tool-1');self.assertEqual(r['status'],'GREEN');self.assertEqual(r['classification'],'PROOF_INPUT_ONLY');self.assertFalse(r['is_primality_proof'])
 def test_digest_mismatch_fails(self):
  q=dict(C);q['candidate_sha256']='a'*64
  with self.assertRaises(ValueError):build_proof_input(POS,N,q,'ECPP','tool-1')
 def test_position_mismatch_fails(self):
  with self.assertRaises(ValueError):build_proof_input(POS+1,N,C,'ECPP','tool-1')
 def test_noncanonical_integer_fails(self):
  with self.assertRaises(ValueError):build_proof_input(POS,'031415',C,'ECPP','tool-1')
 def test_c6_composite_rejected(self):
  q=dict(C);q['result']='COMPOSITE';q['classification']='COMPOSITE_WITNESS'
  with self.assertRaises(ValueError):build_proof_input(POS,N,q,'ECPP','tool-1')
 def test_method_version_required(self):
  with self.assertRaises(ValueError):build_proof_input(POS,N,C,'','tool-1')
if __name__=='__main__':unittest.main()
