import unittest
from pi_prefix_prime.record_comparison_gate import compare_record
D='a'*64;P='b'*64
C10={'schema':'pi-prefix-independent-reproduction-v1','status':'GREEN','candidate_position':100,'candidate_sha256':D,'proof_sha256':P}
C11={'schema':'pi-prefix-formal-theorem-v1','status':'SKIPPED_OPTIONAL','candidate_position':100,'candidate_sha256':D,'proof_sha256':P}
X={'source_name':'snapshot','snapshot_date':'2026-09-17','corpus_sha256':'c'*64,'snapshot_sha256':'d'*64,'largest_certified_position':90}
class C12(unittest.TestCase):
 def test_exceeds_is_comparison_not_record_proof(self):
  r=compare_record(C10,C11,X);self.assertEqual(r['relation'],'EXCEEDS_DECLARED_RECORD');self.assertFalse(r['is_global_record_proof'])
 def test_optional_c11_allowed(self):
  r=compare_record(C10,C11,X);self.assertEqual(r['status'],'GREEN')
 def test_candidate_mismatch_rejected(self):
  q=dict(C11);q['candidate_sha256']='e'*64
  with self.assertRaises(ValueError):compare_record(C10,q,X)
 def test_bad_corpus_digest_rejected(self):
  q=dict(X);q['corpus_sha256']='bad'
  with self.assertRaises(ValueError):compare_record(C10,C11,q)
 def test_below_relation(self):
  q=dict(X);q['largest_certified_position']=110
  self.assertEqual(compare_record(C10,C11,q)['relation'],'BELOW_DECLARED_RECORD')
 def test_no_prior_relation(self):
  q=dict(X);q['largest_certified_position']=None
  self.assertEqual(compare_record(C10,C11,q)['relation'],'NO_PRIOR_CERTIFIED_RECORD')
if __name__=='__main__':unittest.main()
