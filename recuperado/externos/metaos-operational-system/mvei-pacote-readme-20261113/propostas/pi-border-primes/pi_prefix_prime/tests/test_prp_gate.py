import unittest
from pi_prefix_prime.prp_gate import validate_prp
A='a'*64;B='b'*64;C='c'*64;E='e'*64
S={'schema':'pi-prefix-sieve-v3','status':'GREEN','sieve_id':A,'chunk_sha256':B,'candidate_positions_sha256':C,'chunk_start':1,'chunk_end':20}
V={'position':10,'classification':'C5_SURVIVOR','sieve_id':A,'chunk_sha256':B,'event_sha256':E}
P={'classification':'PROBABLE_PRIME_ONLY','algorithm':'BPSW+MR','implementation_version':'test-2','executable_sha256':'d'*64,'candidate_sha256':A,'result':'PROBABLE_PRIME'}
class C6V2(unittest.TestCase):
 def test_prp_is_not_proof(self):
  r=validate_prp(10,S,V,P);self.assertEqual(r['schema'],'pi-prefix-prp-certificate-v2');self.assertFalse(r['is_primality_proof'])
 def test_survivor_position_mismatch(self):
  q=dict(V);q['position']=11
  with self.assertRaises(ValueError):validate_prp(10,S,q,P)
 def test_old_c5_rejected(self):
  q=dict(S);q['schema']='pi-prefix-sieve-v2'
  with self.assertRaises(ValueError):validate_prp(10,q,V,P)
 def test_binding_mismatch(self):
  q=dict(V);q['chunk_sha256']='f'*64
  with self.assertRaises(ValueError):validate_prp(10,S,q,P)
 def test_executable_digest_required(self):
  q=dict(P);q['executable_sha256']='bad'
  with self.assertRaises(ValueError):validate_prp(10,S,V,q)
 def test_overclaim_rejected(self):
  q=dict(P);q['classification']='PROVED_PRIME'
  with self.assertRaises(ValueError):validate_prp(10,S,V,q)
if __name__=='__main__':unittest.main()
