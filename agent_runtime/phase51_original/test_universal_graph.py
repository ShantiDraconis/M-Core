import unittest,tempfile
from pathlib import Path
from evidence import Ledger
from universal_graph import Graph
class GraphTests(unittest.TestCase):
 def setUp(self):
  self.t=tempfile.TemporaryDirectory(); self.p=Path(self.t.name); (self.p/'proof').write_text('candidate'); self.l=Ledger(self.p/'l',self.p); self.g=Graph(self.p/'g',self.l); self.e=self.l.register('claim',['proof'])
 def tearDown(self): self.g.db.close(); self.l.db.close(); self.t.cleanup()
 def add(self,x,k='math',e=None): self.g.add(x,k,'claim','RH',e)
 def test_valid(self): self.add('a',e=self.e); self.assertTrue(self.g.eligible('a'))
 def test_missing(self): self.add('a'); self.assertFalse(self.g.eligible('a'))
 def test_wrong_claim(self): self.assertRaises(PermissionError,self.g.add,'a','math','other','RH',self.e)
 def test_unknown_problem(self): self.assertRaises(PermissionError,self.g.add,'a','math','claim','unknown')
 def test_unknown_dependency(self): self.add('a'); self.assertRaises(PermissionError,self.g.depend,'a','b')
 def test_self(self): self.add('a'); self.assertRaises(PermissionError,self.g.depend,'a','a')
 def test_cycle(self): self.add('a'); self.add('b'); self.g.depend('a','b'); self.assertRaises(PermissionError,self.g.depend,'b','a')
 def test_transitive(self):
  for x in 'abc': self.add(x,e=self.e)
  self.g.depend('a','b'); self.g.depend('b','c'); self.assertEqual(self.g.revoke('c'),set('abc')); self.assertFalse(self.g.eligible('a'))
 def test_independent(self): self.add('a',e=self.e); self.add('b',e=self.e); self.g.revoke('a'); self.assertTrue(self.g.eligible('b'))
 def test_tamper(self): self.add('a',e=self.e); (self.p/'proof').write_text('changed'); self.assertFalse(self.g.eligible('a'))
 def test_gap_rank(self): self.add('a'); self.add('b'); self.g.depend('a','b'); self.assertEqual(self.g.gaps()[0],('b',1))
 def test_empty(self): self.assertRaises(PermissionError,self.g.closure,{'math':[],'bridge':[]})
 def test_no_false_closure(self): self.add('a',e=self.e); self.add('b','bridge',self.e); self.assertFalse(self.g.closure({'math':['a'],'bridge':['b']})['CLOSED_BRIDGE'])
