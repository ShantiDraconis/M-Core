import unittest
from pi_prefix_prime.proof_input_gate import build_proof_input,integer_sha256
N='314159';POS=5;A='a'*64;B='b'*64;T='c'*64
C={'schema':'pi-prefix-prp-certificate-v2','status':'GREEN','candidate_position':POS,'candidate_sha256':integer_sha256(N),'result':'PROBABLE_PRIME','classification':'PROBABLE_PRIME_ONLY','is_primality_proof':False,'c5_survivor_event_sha256':'d'*64}
def go(c=C,method='ECPP'):return build_proof_input(POS,N,c,A,B,method,'tool-2',T)
class C7V2(unittest.TestCase):
 def test_green_is_input_not_proof(self):
  r=go();self.assertEqual(r['schema'],'pi-prefix-proof-input-v2');self.assertFalse(r['is_primality_proof']);self.assertEqual(r['c4_prefix_sha256'],A)
 def test_old_c6_rejected(self):
  q=dict(C);q['schema']='pi-prefix-prp-certificate-v1'
  with self.assertRaises(ValueError):go(q)
 def test_digest_mismatch(self):
  q=dict(C);q['candidate_sha256']='e'*64
  with self.assertRaises(ValueError):go(q)
 def test_unapproved_method(self):
  with self.assertRaises(ValueError):go(method='UNKNOWN')
 def test_noncanonical(self):
  with self.assertRaises(ValueError):build_proof_input(POS,'031415',C,A,B,'ECPP','tool-2',T)
 def test_bad_tool_digest(self):
  with self.assertRaises(ValueError):build_proof_input(POS,N,C,A,B,'ECPP','tool-2','bad')
if __name__=='__main__':unittest.main()
