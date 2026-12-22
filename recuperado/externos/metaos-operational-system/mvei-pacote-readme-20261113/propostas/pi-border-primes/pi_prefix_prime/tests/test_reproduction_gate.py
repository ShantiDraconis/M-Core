import unittest
from pi_prefix_prime.reproduction_gate import certify_reproduction
A='a'*64;B='b'*64;C='c'*64;D='d'*64;E='e'*64;F='f'*64
C9={'schema':'pi-prefix-independent-proof-verification-v2','status':'GREEN','classification':'INDEPENDENT_PRIME_PROOF_VERIFIED','is_primality_proof':True,'candidate_position':5,'candidate_sha256':A,'proof_sha256':B,'prefix_sha256':C,'manifest_digest':D,'c5_survivor_event_sha256':E,'primary_verifier':{'executable_sha256':F,'environment_sha256':A},'independent_verifier':{'executable_sha256':C,'environment_sha256':D}}
R={'candidate_position':5,'candidate_sha256':A,'proof_sha256':B,'result':'PRIME_PROVED','exit_code':0,'fresh_environment':True,'environment_sha256':E,'toolchain':'third-tool','toolchain_version':'3','toolchain_executable_sha256':B,'command':'reproduce proof','stdout_sha256':C,'stderr_sha256':F}
class G9Reproduction(unittest.TestCase):
 def test_green_preserves_chain(self):
  r=certify_reproduction(C9,R);self.assertEqual(r['classification'],'INDEPENDENT_REPRODUCTION_VERIFIED');self.assertEqual(r['manifest_digest'],D)
 def test_old_c9_rejected(self):
  q=dict(C9);q['schema']='pi-prefix-independent-proof-verification-v1'
  with self.assertRaises(ValueError):certify_reproduction(q,R)
 def test_reused_executable_rejected(self):
  q=dict(R);q['toolchain_executable_sha256']=C
  with self.assertRaises(ValueError):certify_reproduction(C9,q)
 def test_reused_environment_rejected(self):
  q=dict(R);q['environment_sha256']=D
  with self.assertRaises(ValueError):certify_reproduction(C9,q)
 def test_stale_environment_rejected(self):
  q=dict(R);q['fresh_environment']=False
  with self.assertRaises(ValueError):certify_reproduction(C9,q)
 def test_position_mismatch_rejected(self):
  q=dict(R);q['candidate_position']=6
  with self.assertRaises(ValueError):certify_reproduction(C9,q)
 def test_failed_result_rejected(self):
  q=dict(R);q['result']='PROBABLE_PRIME'
  with self.assertRaises(ValueError):certify_reproduction(C9,q)
if __name__=='__main__':unittest.main()
