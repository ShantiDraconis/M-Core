import unittest
from pi_prefix_prime.certificate_chain import STAGES,certify,next_stage
class Chain(unittest.TestCase):
 def test_first_green_freezes(self):
  c=certify(STAGES[0][0],{'verified':True},{})
  self.assertEqual(c['status'],'GREEN');self.assertTrue(c['frozen'])
 def test_red_never_freezes(self):
  c=certify(STAGES[0][0],{'verified':False},{})
  self.assertEqual(c['status'],'RED');self.assertFalse(c['frozen'])
 def test_dependency_firewall(self):
  c=certify(STAGES[1][0],{'verified':True},{})
  self.assertEqual(c['status'],'RED')
 def test_advances_only_after_green(self):
  state={}
  for s,_ in STAGES:
   self.assertEqual(next_stage(state),s)
   state[s]=certify(s,{'verified':True},state)
  self.assertIsNone(next_stage(state))
 def test_unfrozen_dependency_is_rejected(self):
  s0=STAGES[0][0];s1=STAGES[1][0]
  fake={s0:{'status':'GREEN','frozen':False}}
  self.assertEqual(certify(s1,{'verified':True},fake)['status'],'RED')
if __name__=='__main__':unittest.main()
