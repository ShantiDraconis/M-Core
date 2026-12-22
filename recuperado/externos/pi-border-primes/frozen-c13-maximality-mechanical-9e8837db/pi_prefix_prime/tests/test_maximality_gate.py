import unittest
from pi_prefix_prime.maximality_gate import certify_maximality
D='a'*64
C={'schema':'pi-prefix-record-comparison-v1','status':'GREEN','candidate_position':5,'candidate_sha256':D}
def row(n):return {'position':n,'classification':'COMPOSITE_SIEVE_WITNESS','witness_sha256':format(n,'064x')}
class C13(unittest.TestCase):
 def test_contiguous_green(self):
  r=certify_maximality(C,8,[row(6),row(7),row(8)]);self.assertEqual(r['covered_positions'],3);self.assertFalse(r['is_global_record_proof'])
 def test_empty_allowed_only_at_bound(self):
  self.assertEqual(certify_maximality(C,5,[])['covered_positions'],0)
 def test_gap_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(C,8,[row(6),row(8)])
 def test_duplicate_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(C,8,[row(6),row(6),row(7),row(8)])
 def test_short_coverage_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(C,8,[row(6),row(7)])
 def test_nonwitness_rejected(self):
  q=row(6);q['classification']='PROBABLE_COMPOSITE'
  with self.assertRaises(ValueError):certify_maximality(C,6,[q])
 def test_bool_bound_rejected(self):
  with self.assertRaises(ValueError):certify_maximality(C,True,[])
if __name__=='__main__':unittest.main()
