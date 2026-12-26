import copy, json, pathlib, unittest
from frontier_queue import plan
SPEC=json.loads(pathlib.Path(__file__).with_name('terminal_frontier_os.json').read_text())
PIN={'fingerprint':'fixture-pin'}
class Tests(unittest.TestCase):
 def test_open_fields_are_not_certified(self):
  p=plan(SPEC,PIN)
  self.assertEqual(len(p['queue']),10)
  self.assertTrue(all(x['status'].startswith(('OPEN','BLOCKED')) for x in p['queue']))
  self.assertEqual(p['terminal_witnesses'],0)
  self.assertFalse(p['ledger_auto_update'])
  self.assertEqual(len(p['contextual_queue']),1)
  self.assertEqual(p['contextual_queue'][0]['target'],'ATK.ExactGlobalFrontierOS.HodgeRemainingAfterPoint C')
  self.assertIn('ATK.HodgeOficial.Coerente C',p['contextual_queue'][0]['requires'])
  self.assertEqual(set(p['contextual_queue'][0]['consumers']),{'hodgeKnown','hodgeMiddle'})
 def test_contextual_fields_not_sent_as_closed_goals(self):
  p=plan(SPEC,PIN,include_open=True)
  self.assertEqual(len([n for n in p['graph']['nodes'] if n['id'].startswith('Goal_')]),11)
  nodes={n['id']:n for n in p['graph']['nodes']}
  self.assertEqual(nodes['Goal_ymOSReduced']['target'],'ATK.YMOS.YM_OS_OneHaar')
  self.assertEqual(nodes['Goal_ymOS']['dependencies'],['Goal_ymOSReduced'])
  self.assertEqual(nodes['Goal_ymOS']['attempts'][0]['proof'],'ATK.YMOS.ym_os_iff_oneHaar.mpr {{Goal_ymOSReduced}}')
  self.assertEqual(nodes['Goal_nsReduced']['target'],'ATK.NSTerminalLocalDischarge.O3BeyondPicard')
  self.assertEqual(nodes['Goal_ns']['dependencies'],['Goal_nsReduced'])
  self.assertEqual(nodes['Goal_bealReduced']['target'],'ATK.BealPowerTwoResidual.ExclusaoResidualPowerTwo')
  self.assertEqual(nodes['Goal_beal']['dependencies'],['Goal_bealReduced'])
  self.assertFalse(any(n['id'] in ('Goal_hodgeKnown','Goal_hodgeMiddle') for n in p['graph']['nodes']))
 def test_exact_known_inputs_and_modularity_transport(self):
  p=plan(SPEC,PIN);ids={n['id'] for n in p['graph']['nodes']}
  self.assertEqual(ids,{'Known_B3','Known_B4','Known_MW','Transport_Modularity','Conditional_Global','Transport_OS3','Transport_Haar','Transport_NS','Transport_Beal','Transport_Hodge','Known_NSUnicidade','Known_NSContinuacao','Known_NSEnergia','Transport_RHRational'})
  self.assertTrue(all(n['pin']==PIN['fingerprint'] for n in p['graph']['nodes']))
 def test_manifest_cannot_inject_candidate_or_replace_target(self):
  for key,value in [('certified_candidate','true'),('target','True')]:
   s=copy.deepcopy(SPEC);s['fields'][0][key]=value
   with self.assertRaises(ValueError):plan(s,PIN)
if __name__=='__main__':unittest.main()
