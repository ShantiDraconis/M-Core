"""Offline verification tests; no Lean rebuild or external calls."""
import json
import tempfile
import unittest
from pathlib import Path
import validar_certificados_delta as v

BASE=Path(__file__).resolve().parent
CERT=json.loads((BASE/'CERTIFICADOS_TESTES_DELTA_20261225.json').read_text())

class EvidenceTests(unittest.TestCase):
    def test_real_bundle(self):
        p, rows=v.validate_payload(CERT)
        self.assertEqual(len(rows),16007)
        self.assertEqual(len(p['files']),909)
        self.assertEqual(list(v.criteria_from_certificate(CERT)),list(v.IDS))
        self.assertEqual(rows['ATK.MordellWeilGeral.mordellWeil'],['propext','Classical.choice','Quot.sound'])
    def test_hash_tamper(self):
        import copy
        c=copy.deepcopy(CERT); c['audit']['sha256']='0'*64
        with self.assertRaises(ValueError):v.validate_payload(c)
    def test_wrong_witness(self):
        import copy
        c=copy.deepcopy(CERT); c['tests']['T05']['witnesses'][0]['declaration']='DoesNotExist'
        with self.assertRaises(ValueError):v.validate_payload(c)
    def test_checkout_matching_and_modified(self):
        # Small controlled fixture tests the same source/pin/registry verifier.
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);k=root/'atk-kernel';(k/'ATK').mkdir(parents=True)
            (k/'ATK'/'A.lean').write_text('theorem a : True := True.intro\n')
            (k/'ATK.lean').write_text('import ATK.A\n')
            (k/'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
            (k/'FINAL_ROOT').mkdir()
            f=k/'FINAL_ROOT'/'FINAL_ROOT.json';f.write_text('{"records":[{"id":"a","estado":"REFUTED"}]}')
            P={'files':{x:v.sha256((k/x).read_bytes()) for x in ['ATK/A.lean','ATK.lean']}}
            C={'git_pins':{'lean-toolchain':v.blob_sha((k/'lean-toolchain').read_bytes())},'tests':{'T17':{'registry_file':'atk-kernel/FINAL_ROOT/FINAL_ROOT.json','registry_git_blob':v.blob_sha(f.read_bytes()),'registry_id':'a'}}}
            self.assertTrue(v.validate_checkout(root,C,P))
            (k/'ATK'/'A.lean').write_text('theorem a : True := by trivial\n')
            with self.assertRaises(ValueError):v.validate_checkout(root,C,P)
    def test_registered_not_terminal(self):
        o=json.loads((BASE/'ORACULO_REVERSO.json').read_text())
        states={x['id']:x['estado'] for x in o['testes_T01_T30']}
        self.assertEqual(len(states),30)
        self.assertEqual(sum(x=='VERIFIED' for x in states.values()),13)
        self.assertEqual(states['T11'],'OPEN_MATH');self.assertEqual(states['T12'],'OPEN_MATH')
        g=json.loads((BASE/'GLOBAL_STATE.json').read_text())
        self.assertTrue(g['obrigacoes']['MW']['CertValid'])
        self.assertEqual(g['FINAL_ROOT']['estado'],'OPEN_MATH')
        self.assertFalse(g['linhas']['BSD']['certificacao_individual']['certificada'])
    def test_missing_checkout_leaves_revalidation(self):
        with tempfile.TemporaryDirectory() as tmp:
            r=Path(tmp);f=r/v.CERT;f.parent.mkdir(parents=True);f.write_text(json.dumps(CERT))
            states=v.criteria_for_repo(r)
            self.assertTrue(all(x[0]=='VERIFICATION_REQUIRED' for x in states.values()))

if __name__=='__main__':unittest.main()
