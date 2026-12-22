import unittest
from pi_prefix_prime.record_comparison_gate import compare_record
D='a'*64;P='b'*64;X='c'*64;M='d'*64;S='e'*64
C10={'schema':'pi-prefix-independent-reproduction-v2','status':'GREEN','classification':'INDEPENDENT_REPRODUCTION_VERIFIED','candidate_position':100,'candidate_sha256':D,'proof_sha256':P,'prefix_sha256':X,'manifest_digest':M,'c5_survivor_event_sha256':S}
C11={'schema':'pi-prefix-formal-theorem-v2','status':'SKIPPED_OPTIONAL','candidate_position':100,'candidate_sha256':D,'proof_sha256':P,'prefix_sha256':X,'manifest_digest':M,'c5_survivor_event_sha256':S}
R={'source_name':'snapshot','snapshot_date':'2026-09-17','corpus_sha256':'f'*64,'snapshot_sha256':'1'*64,'largest_certified_position':90}
class C12(unittest.TestCase):
 def test_exceeds_is_comparison_not_record_proof(self):
  r=compare_record(C10,C11,R);self.assertEqual(r['relation'],'EXCEEDS_DECLARED_RECORD');self.assertFalse(r['is_global_record_proof']);self.assertEqual(r['schema'],'pi-prefix-record-comparison-v2')
 def test_optional_c11_allowed(self):self.assertEqual(compare_record(C10,C11,R)['manifest_digest'],M)
 def test_old_c10_rejected(self):
  q=dict(C10);q['schema']='pi-prefix-independent-reproduction-v1'
  with self.assertRaises(ValueError):compare_record(q,C11,R)
 def test_binding_mismatch_rejected(self):
  q=dict(C11);q['prefix_sha256']='2'*64
  with self.assertRaises(ValueError):compare_record(C10,q,R)
 def test_bad_corpus_digest_rejected(self):
  q=dict(R);q['corpus_sha256']='bad'
  with self.assertRaises(ValueError):compare_record(C10,C11,q)
 def test_no_prior_relation(self):
  q=dict(R);q['largest_certified_position']=None
  self.assertEqual(compare_record(C10,C11,q)['relation'],'NO_PRIOR_CERTIFIED_RECORD')
if __name__=='__main__':unittest.main()
