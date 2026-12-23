import hashlib,tempfile,unittest
from pathlib import Path
from pi314t_extraction.decoder_gate import validate_decoder_evidence,require_decoded_input
class DecoderGate(unittest.TestCase):
 def evidence(self,data=b'1415926535',source=b'compressed'):
  return {'schema':'pi314t-decoder-evidence-v2','source_key':'data/x.ycd','decoder_name':'test-decoder','decoder_version':'1',
   'source_sha256':hashlib.sha256(source).hexdigest(),'decoded_sha256':hashlib.sha256(data).hexdigest(),
   'decoded_digits':10,'range_start':1,'range_end':10,'command':'decoder source output'}
 def test_complete_evidence_green(self): self.assertEqual(validate_decoder_evidence(self.evidence(),'data/x.ycd')['status'],'GREEN')
 def test_non_ycd_red(self): self.assertEqual(validate_decoder_evidence(self.evidence(),'data/x.txt')['status'],'RED')
 def test_missing_decoder_red(self):
  e=self.evidence();e['decoder_version']='';self.assertEqual(validate_decoder_evidence(e,'data/x.ycd')['status'],'RED')
 def test_range_mismatch_red(self):
  e=self.evidence();e['range_end']=11;self.assertEqual(validate_decoder_evidence(e,'data/x.ycd')['status'],'RED')
 def test_fake_verified_does_not_matter(self):
  e=self.evidence();e['verified']=True;e['range_end']=99;self.assertEqual(validate_decoder_evidence(e,'data/x.ycd')['status'],'RED')
 def test_decoded_hash_mismatch_fails(self):
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'d';p.write_bytes(b'2718281828')
   with self.assertRaises(ValueError): require_decoded_input('data/x.ycd',p,self.evidence())
 def test_invalid_byte_fails(self):
  data=b'14159X6535';e=self.evidence(data);e['decoded_digits']=10
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'d';p.write_bytes(data)
   with self.assertRaises(ValueError): require_decoded_input('data/x.ycd',p,e)
 def test_digit_count_mismatch_fails(self):
  data=b'1415926535\n';e=self.evidence(data);e['decoded_digits']=9;e['range_end']=9
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'d';p.write_bytes(data)
   with self.assertRaises(ValueError): require_decoded_input('data/x.ycd',p,e)
 def test_source_hash_mismatch_fails(self):
  data=b'1415926535';source=b'compressed'
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'d';s=Path(d)/'s.ycd';p.write_bytes(data);s.write_bytes(b'changed')
   with self.assertRaises(ValueError): require_decoded_input('data/x.ycd',p,self.evidence(data,source),s)
 def test_derived_stream_passes(self):
  data=b'1415926535';source=b'compressed'
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'d';s=Path(d)/'s.ycd';p.write_bytes(data);s.write_bytes(source)
   r=require_decoded_input('data/x.ycd',p,self.evidence(data,source),s)
   self.assertEqual(r['status'],'GREEN');self.assertTrue(r['derived']['source_sha256_checked'])
if __name__=='__main__':unittest.main()
