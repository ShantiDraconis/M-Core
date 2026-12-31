import unittest,tempfile,pathlib,hashlib
from SGD.Engines.learning_engine import record_obstruction, next_independent_route

class ObstructionLearning(unittest.TestCase):
    def test_no_truth_from_timeout_or_finite_model(self):
        with tempfile.TemporaryDirectory() as t:
            p=pathlib.Path(t)/'attempts.jsonl'
            e=pathlib.Path(t)/'log'; e.write_text('timeout, no proof term')
            r=record_obstruction(p,target='W03',route='scalar',fingerprint='a'*64,outcome='TIMEOUT',evidence=e,scope='NATIVE_TARGET')
            self.assertEqual(r['kind'],'OPERATIONAL_LIMIT')
            self.assertFalse(r['mathematical_refutation']);self.assertFalse(r['terminal_discharge'])
            r=record_obstruction(p,target='W03',route='model',fingerprint='a'*64,outcome='SEPARATING_FINITE_MODEL',evidence=e,scope='ABSTRACT_GRAPH_ONLY')
            self.assertEqual(r['kind'],'PREMISE_INSUFFICIENCY_CANDIDATE');self.assertFalse(r['mathematical_refutation'])
    def test_fixed_fingerprint_switches_after_two_distinct_attempts(self):
        with tempfile.TemporaryDirectory() as t:
            p=pathlib.Path(t)/'attempts.jsonl'
            e=pathlib.Path(t)/'log';e.write_text('first failure')
            args=dict(target='W07',route='pairing',fingerprint='b'*64,outcome='PROOF_SEARCH_EXHAUSTED',evidence=e,scope='NATIVE_TARGET')
            record_obstruction(p,**args);record_obstruction(p,**args)
            self.assertEqual(next_independent_route(p,'W07','b'*64,['pairing','arithmetic']),'pairing')
            e.write_text('second failure, changed tactic');record_obstruction(p,**args)
            self.assertEqual(next_independent_route(p,'W07','b'*64,['pairing','arithmetic']),'arithmetic')
            self.assertEqual(next_independent_route(p,'W07','c'*64,['pairing','arithmetic']),'pairing')
    def test_parameter_underdetermination_is_not_nonexistence(self):
        with tempfile.TemporaryDirectory() as t:
            p=pathlib.Path(t)/'attempts.jsonl';e=pathlib.Path(t)/'e';e.write_text('nontrivial nullspace')
            r=record_obstruction(p,target='P18',route='rref',fingerprint='d'*64,outcome='FREE_PARAMETER',evidence=e,scope='EXACT_AFFINE_MODEL')
            self.assertEqual(r['kind'],'PARAMETER_UNDERDETERMINATION');self.assertFalse(r['terminal_discharge'])
    def test_no_promoted_refutation_without_independent_check(self):
        with tempfile.TemporaryDirectory() as t:
            p=pathlib.Path(t)/'attempts.jsonl';e=pathlib.Path(t)/'e';e.write_text('claim only')
            r=record_obstruction(p,target='W04',route='raw',fingerprint='e'*64,outcome='REFUTATION_CANDIDATE',evidence=e,scope='RAW_MODEL_ONLY')
            self.assertFalse(r['mathematical_refutation']);self.assertEqual(r['kind'],'COUNTEREXAMPLE_PENDING_TYPE_CORRESPONDENCE')
