import unittest
from pi_prefix_prime.proof_verifier_gate import certify_independent_verification
A='a'*64;B='b'*64;C='c'*64;D='d'*64;E='e'*64;F='f'*64
C8={'schema':'pi-prefix-prime-proof-v2','status':'GREEN','classification':'PRIME_PROOF_VERIFIED','is_primality_proof':True,'candidate_position':5,'candidate_sha256':A,'proof_sha256':B,'prefix_sha256':C,'manifest_digest':D,'c5_survivor_event_sha256':E,'verifier_name':'primary','verifier_version':'1','verifier_executable_sha256':F,'environment_sha256':A}
V={'candidate_position':5,'candidate_sha256':A,'proof_sha256':B,'result':'PRIME_PROVED','exit_code':0,'deterministic':True,'verifier_name':'independent','verifier_version':'2','verifier_executable_sha256':C,'environment_sha256':D,'command':'verify proof','stdout_sha256':E,'stderr_sha256':F}
class G9(unittest.TestCase):
 def test_green_preserves_bindings(self):
  r=certify_independent_verification(C8,V);self.assertEqual(r['classification'],'INDEPENDENT_PRIME_PROOF_VERIFIED');self.assertEqual(r['prefix_sha256'],C);self.assertEqual(r['manifest_digest'],D)
 def test_old_c8_rejected(self):
  q=dict(C8);q['schema']='pi-prefix-prime-proof-v1'
  with self.assertRaises(ValueError):certify_independent_verification(q,V)
 def test_same_executable_rejected(self):
  q=dict(V);q['verifier_executable_sha256']=F
  with self.assertRaises(ValueError):certify_independent_verification(C8,q)
 def test_same_environment_rejected(self):
  q=dict(V);q['environment_sha256']=A
  with self.assertRaises(ValueError):certify_independent_verification(C8,q)
 def test_proof_mismatch_rejected(self):
  q=dict(V);q['proof_sha256']=C
  with self.assertRaises(ValueError):certify_independent_verification(C8,q)
 def test_position_mismatch_rejected(self):
  q=dict(V);q['candidate_position']=6
  with self.assertRaises(ValueError):certify_independent_verification(C8,q)
 def test_nondeterministic_rejected(self):
  q=dict(V);q['deterministic']=False
  with self.assertRaises(ValueError):certify_independent_verification(C8,q)
if __name__=='__main__':unittest.main()
