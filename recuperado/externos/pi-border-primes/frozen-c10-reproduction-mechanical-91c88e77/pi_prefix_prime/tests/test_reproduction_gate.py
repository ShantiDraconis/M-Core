import unittest
from pi_prefix_prime.reproduction_gate import certify_reproduction
D='a'*64;P='b'*64
C={'schema':'pi-prefix-independent-proof-verification-v1','status':'GREEN','classification':'INDEPENDENT_PRIME_PROOF_VERIFIED','candidate_position':5,'candidate_sha256':D,'proof_sha256':P,'independent_verifier':{'name':'verifier-b','version':'2'}}
R={'candidate_position':5,'candidate_sha256':D,'proof_sha256':P,'result':'PRIME_PROVED','exit_code':0,'fresh_environment':True,'environment_id':'runner-fresh-1','toolchain':'verifier-c','toolchain_version':'3'}
class C10(unittest.TestCase):
 def test_reproduction_green(self):
  r=certify_reproduction(C,R);self.assertEqual(r['classification'],'INDEPENDENT_REPRODUCTION_VERIFIED')
 def test_stale_environment_rejected(self):
  q=dict(R);q['fresh_environment']=False
  with self.assertRaises(ValueError):certify_reproduction(C,q)
 def test_position_mismatch_rejected(self):
  q=dict(R);q['candidate_position']=6
  with self.assertRaises(ValueError):certify_reproduction(C,q)
 def test_digest_mismatch_rejected(self):
  q=dict(R);q['proof_sha256']='c'*64
  with self.assertRaises(ValueError):certify_reproduction(C,q)
 def test_same_toolchain_as_c9_rejected(self):
  q=dict(R);q['toolchain']='verifier-b';q['toolchain_version']='2'
  with self.assertRaises(ValueError):certify_reproduction(C,q)
 def test_failed_result_rejected(self):
  q=dict(R);q['result']='PROBABLE_PRIME'
  with self.assertRaises(ValueError):certify_reproduction(C,q)
if __name__=='__main__':unittest.main()
