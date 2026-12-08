import unittest,tempfile
from pathlib import Path
from evidence import Ledger,replay_preflight
class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.root=Path(self.tmp.name); (self.root/'proof.lean').write_text('example : True := trivial'); self.l=Ledger(self.root/'ledger.db',self.root)
    def tearDown(self): self.l.db.close(); self.tmp.cleanup()
    def reg(self): return self.l.register('claim',['proof.lean'])
    def test_valid(self): self.assertEqual(self.l.verify(self.reg())['claim'],'claim')
    def test_mutation(self):
        k=self.reg(); (self.root/'proof.lean').write_text('changed'); self.assertRaises(PermissionError,self.l.verify,k)
    def test_missing(self): self.assertRaises(PermissionError,self.l.verify,'missing')
    def test_empty(self): self.assertRaises(PermissionError,self.l.register,'claim',[])
    def test_traversal(self): self.assertRaises(PermissionError,self.l.register,'claim',['../outside'])
    def test_absolute(self): self.assertRaises(PermissionError,self.l.register,'claim',[str(self.root/'proof.lean')])
    def test_tampered_manifest(self):
        k=self.reg(); self.l.db.execute('UPDATE evidence SET manifest=?',(b'{}',)); self.assertRaises(PermissionError,self.l.verify,k)
    def test_restart(self):
        k=self.reg(); self.l.db.close(); self.l=Ledger(self.root/'ledger.db',self.root); self.assertEqual(self.l.verify(k)['claim'],'claim')
    def test_deterministic(self): self.assertEqual(self.reg(),self.reg())
    def test_preflight(self): self.assertFalse(replay_preflight(self.l,self.reg())['certified'])
