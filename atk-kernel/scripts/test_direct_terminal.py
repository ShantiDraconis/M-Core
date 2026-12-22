"""Synthetic orchestration tests only; no mathematical certificate is asserted."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
import direct_terminal as d

CONFIG = json.loads(Path(__file__).with_name("direct_terminal_gates.json").read_text())

class DirectTests(unittest.TestCase):
    def test_absent_and_unbound(self):
        with tempfile.TemporaryDirectory() as p:
            r=d.compute(Path(p),CONFIG,True,runner=lambda *a: self.fail("unexpected Lean call"))
            self.assertEqual(r["summary"]["LINES_GREEN"],"0/7")
            self.assertIsNone(r["summary"]["FINAL_ROOT"])
            self.assertEqual(r["lines"][4]["proof"]["reason"],"CANONICAL_TARGET_UNBOUND")

    def test_target_cannot_be_weakened(self):
        c=copy.deepcopy(CONFIG)
        c["lines"][0]["statement"]="True"
        with tempfile.TemporaryDirectory() as p:
            with self.assertRaises(ValueError): d.compute(Path(p),c,True)

    def test_fresh_kernel_result_and_conflict(self):
        with tempfile.TemporaryDirectory() as p:
            root=Path(p)
            folder=root/"ATK/Terminal/Direct"
            folder.mkdir(parents=True)
            for n in ("RH","RHRefutacao"):
                (folder/(n+".lean")).write_text("-- synthetic fixture, not Lean proof")
            def fake(root,cmd,timeout):
                if cmd[1]=="build": return 0,""
                src=Path(cmd[-1]).read_text()
                name=src.split("#print axioms ")[1].splitlines()[0]
                return 0,f"'{name}' does not depend on any axioms"
            r=d.compute(root,CONFIG,True,runner=fake)
            self.assertEqual(r["lines"][0]["estado"],"INCONSISTENTE")
            self.assertEqual(r["summary"]["RESOLVED"],"0/7")
            self.assertFalse(r["summary"]["CLOSED_MATH"])

    def test_bad_axioms_and_unavailable(self):
        with tempfile.TemporaryDirectory() as p:
            root=Path(p); folder=root/"ATK/Terminal/Direct"; folder.mkdir(parents=True)
            (folder/"RH.lean").write_text("-- synthetic fixture")
            def fake(root,cmd,timeout):
                if cmd[1]=="build": return 0,""
                return 0,"'ATK.Terminal.Direct.RH.terminal' depends on axioms: [sorryAx]"
            r=d.compute(root,CONFIG,True,runner=fake)
            self.assertFalse(r["lines"][0]["proof"]["ok"])
            r=d.compute(root,CONFIG,False,runner=lambda *a: self.fail("unexpected Lean call"))
            self.assertEqual(r["lines"][0]["proof"]["reason"],"KERNEL_UNAVAILABLE")

if __name__=="__main__": unittest.main()
