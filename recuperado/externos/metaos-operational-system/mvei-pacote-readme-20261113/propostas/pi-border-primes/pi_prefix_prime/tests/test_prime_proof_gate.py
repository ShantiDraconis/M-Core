import hashlib,unittest
from pi_prefix_prime.prime_proof_gate import certify_prime
D='a'*64;A=b'proof-certificate';P=hashlib.sha256(A).hexdigest();H='b'*64
I={'schema':'pi-prefix-proof-input-v2','status':'GREEN','classification':'PROOF_INPUT_ONLY','is_primality_proof':False,'candidate_position':5,'candidate_sha256':D,'proof_method':'ECPP','proof_tool_sha256':'c'*64,'c4_prefix_sha256':'d'*64,'manifest_digest':'e'*64,'c5_survivor_event_sha256':'f'*64}
V={'proof_sha256':P,'candidate_sha256':D,'method':'ECPP','verifier_name':'ecpp-verifier','verifier_version':'2','verifier_executable_sha256':H,'environment_sha256':'1'*64,'command':'verify proof.cert','stdout_sha256':'2'*64,'stderr_sha256':'3'*64,'deterministic':True,'exit_code':0,'result':'PRIME_PROVED'}
class C8V2(unittest.TestCase):
 def test_green_preserves_bindings(self):
  r=certify_prime(I,A,V);self.assertTrue(r['is_primality_proof']);self.assertEqual(r['schema'],'pi-prefix-prime-proof-v2');self.assertEqual(r['manifest_digest'],I['manifest_digest'])
 def test_old_c7_rejected(self):
  q=dict(I);q['schema']='pi-prefix-proof-input-v1'
  with self.assertRaises(ValueError):certify_prime(q,A,V)
 def test_changed_artifact(self):
  with self.assertRaises(ValueError):certify_prime(I,A+b'x',V)
 def test_candidate_mismatch(self):
  q=dict(V);q['candidate_sha256']='9'*64
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_missing_executable_digest(self):
  q=dict(V);q.pop('verifier_executable_sha256')
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_bad_environment_digest(self):
  q=dict(V);q['environment_sha256']='bad'
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_nondeterministic(self):
  q=dict(V);q['deterministic']=False
  with self.assertRaises(ValueError):certify_prime(I,A,q)
 def test_probable_prime_not_proof(self):
  q=dict(V);q['result']='PROBABLE_PRIME'
  with self.assertRaises(ValueError):certify_prime(I,A,q)
if __name__=='__main__':unittest.main()
