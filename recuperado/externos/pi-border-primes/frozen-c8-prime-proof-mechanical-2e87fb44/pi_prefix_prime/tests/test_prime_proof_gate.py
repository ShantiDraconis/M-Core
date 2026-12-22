import hashlib,unittest
from pi_prefix_prime.prime_proof_gate import certify_prime
D='a'*64;A=b'proof-certificate';P=hashlib.sha256(A).hexdigest()
I={'schema':'pi-prefix-proof-input-v1','status':'GREEN','classification':'PROOF_INPUT_ONLY','candidate_position':5,'candidate_sha256':D,'proof_method':'ECPP'}
V={'proof_sha256':P,'candidate_sha256':D,'method':'ECPP','verifier_name':'ecpp-verifier','verifier_version':'1','deterministic':True,'exit_code':0,'result':'PRIME_PROVED'}
class C8(unittest.TestCase):
 def test_verified_proof_green(self):
  r=certify_prime(I,A,V);self.assertTrue(r['is_primality_proof']);self.assertEqual(r['classification'],'PRIME_PROOF_VERIFIED')
 def test_empty_artifact_fails(self):
  with self.assertRaises(ValueError):certify_prime(I,b'',V)
 def test_changed_artifact_fails(self):
  with self.assertRaises(ValueError):certify_prime(I,A+b'x',V)
 def test_candidate_mismatch_fails(self):
  q=dict(V);q['candidate_sha256']='b'*64
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_nondeterministic_fails(self):
  q=dict(V);q['deterministic']=False
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_nonzero_exit_fails(self):
  q=dict(V);q['exit_code']=1
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_probable_prime_not_enough(self):
  q=dict(V);q['result']='PROBABLE_PRIME'
  with self.assertRaises(ValueError):certify_prime(I,A,q)
if __name__=='__main__':unittest.main()
