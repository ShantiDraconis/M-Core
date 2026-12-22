import unittest,tempfile,os
from anti_loop import Budget
class Tests(unittest.TestCase):
 def setUp(self):
  self.tmp=tempfile.TemporaryDirectory(); self.path=os.path.join(self.tmp.name,'db'); self.b=Budget(self.path,2,2,3,2)
 def tearDown(self): self.b.db.close(); self.tmp.cleanup()
 def go(self,n=0,route='r',oid='o',cycle='c',depth=0):
  s=dict(statement='P',candidate=str(n),hypotheses=[],dependencies=[],toolchain='lean',error='error',policy='v1'); return self.b.admit(oid,cycle,route,s,depth)
 def test_first(self): self.assertEqual(self.go()['action'],'REPAIR_ALLOWED')
 def test_repeat(self): self.go(); self.assertEqual(self.go()['reason'],'REPEAT')
 def test_cross_route(self): self.go(); self.assertEqual(self.go(route='s')['reason'],'REPEAT')
 def test_route(self): self.go(); self.go(1); self.assertEqual(self.go(2)['reason'],'ROUTE')
 def test_routes(self): self.go(); self.go(1,'s'); self.assertEqual(self.go(2,'t')['reason'],'ROUTES')
 def test_total(self): self.go(); self.go(1); self.go(2,'s'); self.assertEqual(self.go(3,'s')['reason'],'TOTAL')
 def test_depth(self): self.assertEqual(self.go(depth=3)['reason'],'DEPTH')
 def test_isolation(self): self.go(); self.assertIsNone(self.go(oid='p')['reason'])
 def test_cycle(self): self.go(); self.assertIsNone(self.go(cycle='d')['reason'])
 def test_restart(self): self.go(); self.b.db.close(); self.b=Budget(self.path); self.assertEqual(self.go()['reason'],'REPEAT')
