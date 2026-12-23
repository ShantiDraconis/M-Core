import unittest
from pi_prefix_prime.proof_verifier_gate import certify_independent_verification
D='a'*64;P='b'*64
C={'schema':'pi-prefix-prime-proof-v1','status':'GREEN','classification':'PRIME_PROOF_VERIFIED','is_primality_proof':True,'candidate_position':5,'candidate_sha256':D,'proof_sha256':P,'verifier_name':'primary','verifier_version':'1'}
V={'candidate_sha256':D,'proof_sha256':P,'result':'PRIME_PROVED','exit_code':0,'deterministic':True,'verifier_name':'independent','verifier_version':'2'}
class C9(unittest.TestCase):
 def test_independent_green(self):
  r=certify_independent_verification(C,V);self.assertEqual(r['status'],'GREEN');self.assertEqual(r['classification'],'INDEPENDENT_PRIME_PROOF_VERIFIED')
 def test_same_verifier_rejected(self):
  q=dict(V);q['verifier_name']='primary';q['verifier_version']='1'
  with self.assertRaises(ValueError):certify_independent_verification(C,q)
 def test_proof_mismatch_rejected(self):
  q=dict(V);q['proof_sha256']='c'*64
  with self.assertRaises(ValueError):certify_independent_verification(C,q)
 def test_candidate_mismatch_rejected(self):
  q=dict(V);q['candidate_sha256']='c'*64
  with self.assertRaises(ValueError):certify_independent_verification(C,q)
 def test_nondeterministic_rejected(self):
  q=dict(V);q['deterministic']=False
  with self.assertRaises(ValueError):certify_independent_verification(C,q)
 def test_nonzero_exit_rejected(self):
  q=dict(V);q['exit_code']=1
  with self.assertRaises(ValueError):certify_independent_verification(C,q)
if __name__=='__main__':unittest.main()
