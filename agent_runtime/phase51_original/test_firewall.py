import unittest
from firewall import preflight
class FirewallTests(unittest.TestCase):
 def setUp(self): self.i={n:{'path':n+'.lean','status':'GREEN','axioms_ok':True,'sha256':'a'*64,'deps':[]} for n in ['a','b']}; self.i['a']['deps']=['b']
 def runcheck(self): return preflight('target',['a'],self.i)
 def deny(self):
  with self.assertRaises(PermissionError): self.runcheck()
 def test_valid(self): self.assertEqual(set(self.runcheck()[0]['closure']),{'a','b'})
 def test_target(self): self.i['b']['deps']=['target']; self.deny()
 def test_cycle(self): self.i['b']['deps']=['a']; self.deny()
 def test_unknown(self): self.i['b']['deps']=['unknown']; self.deny()
 def test_contamination(self): self.i['b']['path']='src/Contaminated/b.lean'; self.deny()
 def test_quarantine(self): self.i['b']['path']='quarantine/b.lean'; self.deny()
 def test_traversal(self): self.i['b']['path']='../b.lean'; self.deny()
 def test_conditional(self): self.i['b']['status']='CONDITIONAL'; self.deny()
 def test_axioms(self): self.i['b']['axioms_ok']=False; self.deny()
 def test_digest(self): self.i['b']['sha256']='bad'; self.deny()
 def test_missing_deps(self): del self.i['b']['deps']; self.deny()
 def test_forbidden(self):
  with self.assertRaises(PermissionError): preflight('target',['a'],self.i,['b'])
 def test_manifest_change(self):
  h=self.runcheck()[1]; self.i['b']['sha256']='b'*64; self.assertNotEqual(h,self.runcheck()[1])
