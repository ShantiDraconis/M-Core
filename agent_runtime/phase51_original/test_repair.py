import unittest,tempfile
from pathlib import Path
from repair import diagnose,RepairRouter
class RepairTests(unittest.TestCase):
 def setUp(self):
  self.tmp=tempfile.TemporaryDirectory(); self.path=Path(self.tmp.name)/'repair.db'; self.r=RepairRouter(self.path,2)
 def tearDown(self): self.r.db.close(); self.tmp.cleanup()
 def runlog(self,log,oid='x',route='r'): return self.r.route(oid,route,log,1)['action']
 def test_environment(self): self.assertEqual(self.runlog('missing manifest'),'REPAIR_ENVIRONMENT')
 def test_gap(self): self.assertEqual(self.runlog('unsolved goals'),'PRODUCER')
 def test_formalization(self): self.assertEqual(self.runlog('type mismatch'),'FORMALIZER')
 def test_contamination(self): self.assertEqual(self.runlog('sorry and unsolved goals'),'QUARANTINE_REQUEST')
 def test_unknown(self): self.assertEqual(self.runlog('other'),'MANUAL_REVIEW')
 def test_ambiguous(self): self.assertEqual(self.runlog('type mismatch; unsolved goals'),'MANUAL_REVIEW')
 def test_success_rejected(self):
  with self.assertRaises(PermissionError): diagnose('ok',0)
 def test_repeat(self):
  self.runlog('type mismatch'); self.assertEqual(self.runlog('type mismatch'),'FINAL_ROOT_REVIEW')
 def test_budget(self):
  self.runlog('type mismatch 1'); self.runlog('type mismatch 2'); self.assertEqual(self.runlog('type mismatch 3'),'FINAL_ROOT_REVIEW')
 def test_restart(self):
  self.runlog('unsolved goals'); self.r.db.close(); self.r=RepairRouter(self.path,2); self.assertEqual(self.runlog('unsolved goals'),'FINAL_ROOT_REVIEW')
 def test_isolation(self):
  self.runlog('unsolved goals'); self.assertEqual(self.runlog('unsolved goals','y'),'PRODUCER')
 def test_new_route(self):
  self.runlog('unsolved goals'); self.assertEqual(self.runlog('unsolved goals',route='s'),'PRODUCER')
