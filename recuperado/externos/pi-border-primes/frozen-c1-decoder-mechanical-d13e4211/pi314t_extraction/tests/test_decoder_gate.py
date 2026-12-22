import hashlib,tempfile,unittest
from pathlib import Path
from pi314t_extraction.decoder_gate import validate_decoder_evidence,require_decoded_input

class DecoderGate(unittest.TestCase):
 def evidence(self,data=b'1415926535'):
  h=hashlib.sha256(data).hexdigest()
  return {'schema':'pi314t-decoder-evidence-v1','source_key':'data/x.ycd','decoder_name':'test-decoder','decoder_version':'1','source_sha256':'0'*64,'decoded_sha256':h,'decoded_digits':10,'range_start':1,'range_end':10,'command':'decoder source output','verified':True}
 def test_complete_evidence_green(self):
  self.assertEqual(validate_decoder_evidence(self.evidence(),'data/x.ycd')['status'],'GREEN')
 def test_raw_non_ycd_cannot_impersonate_c1(self):
  self.assertEqual(validate_decoder_evidence(self.evidence(),'data/x.txt')['status'],'RED')
 def test_missing_decoder_identity_red(self):
  e=self.evidence();e['decoder_version']=''
  self.assertEqual(validate_decoder_evidence(e,'data/x.ycd')['status'],'RED')
 def test_hash_mismatch_fails_closed(self):
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'decoded.txt';p.write_bytes(b'2718281828')
   with self.assertRaises(ValueError): require_decoded_input('data/x.ycd',p,self.evidence())
 def test_verified_decoded_stream_passes(self):
  data=b'1415926535'
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'decoded.txt';p.write_bytes(data)
   self.assertEqual(require_decoded_input('data/x.ycd',p,self.evidence(data))['status'],'GREEN')
if __name__=='__main__':unittest.main()
