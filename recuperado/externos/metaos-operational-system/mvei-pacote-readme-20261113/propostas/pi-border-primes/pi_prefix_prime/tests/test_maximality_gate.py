import unittest
from pi_prefix_prime.maximality_gate import certify_maximality
A='a'*64;B='b'*64;C='c'*64;D='d'*64;E='e'*64
R={'schema':'pi-prefix-record-comparison-v2','status':'GREEN','candidate_position':5,'candidate_sha256':A,'proof_sha256':B,'prefix_sha256':C,'manifest_digest':D,'c5_survivor_event_sha256':E}
def iv(a,b,cls='COMPOSITE_SIEVE_WITNESS'):return {'start':a,'end':b,'count':b-a+1,'classification':cls,'witness_root_sha256':format(a,'064x')}
class C13(unittest.TestCase):
 def test_compact_contiguous_green(self):
  r=certify_maximality(R,10,[iv(6,8),iv(9,10,'COMPOSITE_PROOF')]);self.assertEqual(r['covered_positions'],5);self.assertEqual(r['interval_count'],2);self.assertFalse(r['is_global_record_proof'])
 def test_empty_allowed_only_at_bound(self):self.assertEqual(certify_maximality(R,5,[])['covered_positions'],0)
 def test_gap_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(R,10,[iv(6,8),iv(10,10)])
 def test_overlap_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(R,10,[iv(6,8),iv(8,10)])
 def test_short_coverage_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(R,10,[iv(6,9)])
 def test_count_mismatch_rejected(self):
  q=iv(6,10);q['count']=4
  with self.assertRaises(ValueError):certify_maximality(R,10,[q])
 def test_nonwitness_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(R,10,[iv(6,10,'PROBABLE_COMPOSITE')])
 def test_old_c12_rejected(self):
  q=dict(R);q['schema']='pi-prefix-record-comparison-v1'
  with self.assertRaises(ValueError):certify_maximality(q,5,[])
if __name__=='__main__':unittest.main()
