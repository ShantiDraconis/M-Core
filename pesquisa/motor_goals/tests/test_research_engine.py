import hashlib
import json
import os
import pathlib
import tempfile
import unittest

from research_engine import run_task

LEAN = pathlib.Path(os.environ.get("LEAN_BIN", "../modern16/lean-4.35.0-linux/bin/lean")).resolve()

def task(id, target, route="new", attempts=None, consumer=None, source=None):
    return dict(id=id, route=route, imports=["Lean"], target=target,
                source=source, consumer=consumer, attempts=attempts or [])

def candidate(name, polarity, proof):
    return dict(name=name, polarity=polarity, proof=proof)

class ResearchTests(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.path = pathlib.Path(self.d.name)

    def tearDown(self):
        self.d.cleanup()

    def run(self, *args, **kwargs):
        return super().run(*args, **kwargs)

    def execute(self, t):
        return run_task(t, lean=LEAN, workdir=self.path, dependency_fingerprint="core-lean-4.35-test", timeout=15)

    def test_published_producer_exact_and_real_consumer(self):
        src=self.path/"Original.lean"
        src.write_text("theorem original (h : 0 < (1:Nat)) : 0 < (2:Nat) := by omega\n")
        # For this isolated test, compile original module before invoking engine.
        import subprocess
        subprocess.run([str(LEAN),"-o",str(self.path/"Original.olean"),str(src)],
                       cwd=self.path,check=True,capture_output=True,text=True,
                       env={**os.environ,"LEAN_PATH":str(self.path)})
        blob=hashlib.sha1(b"blob "+str(src.stat().st_size).encode()+b"\0"+src.read_bytes()).hexdigest()
        t=task("published1","0 < (1 : Nat)",route="published",
            attempts=[candidate("direct","prove","by decide")],
            consumer={"name":"original","target":"0 < (2:Nat)","application":"original {proof}"},
            source={"path":str(src),"git_blob":blob,"reference":"isolated-source-test"})
        t["imports"]=["Lean","Original"]
        r=self.execute(t)
        self.assertEqual(r["status"],"KERNEL_OK_CONSUMER_EXACT")
        self.assertEqual(r["polarity"],"prove")
        self.assertTrue((self.path/"published1"/"attempt_direct"/"Candidate.olean").exists())

    def test_new_math_negative_route(self):
        r=self.execute(task("negative","∀ n : Nat, n + 1 = n",attempts=[
            candidate("failed-positive","prove","by intro n; rfl"),
            candidate("counterexample","refute","by intro h; have hz := h 0; omega")]))
        self.assertEqual(r["status"],"KERNEL_REFUTED_EXACT")
        self.assertEqual(r["polarity"],"refute")
        self.assertEqual(len(r["attempts"]),2)

    def test_automatic_positive_and_negative_synthesis(self):
        pos=task("auto_positive","(2 : Nat) + 3 = 5",route="published")
        neg=task("auto_negative","(2 : Nat) + 3 = 6",route="new")
        self.assertEqual(self.execute(pos)["status"],"KERNEL_PROOF_ONLY")
        self.assertEqual(self.execute(neg)["status"],"KERNEL_REFUTED_EXACT")
        self.assertTrue(self.execute(neg)["attempts"])

    def test_missing_proof_does_not_close(self):
        r=self.execute(task("open","False",attempts=[candidate("bad","prove","by assumption")]))
        self.assertEqual(r["status"],"OPEN")
        self.assertIsNone(r["proof"])

    def test_admission_rejected(self):
        r=self.execute(task("admit_test","False",attempts=[candidate("candidate","prove","by sorry")]))
        self.assertEqual(r["status"],"OPEN")
        self.assertEqual(r["attempts"][0]["status"],"REJECTED_UNSAFE_OR_PLACEHOLDER")

    def test_consumer_mismatch_rejected(self):
        src=self.path/"OriginalConsumer.lean"
        src.write_text("theorem original (h : True) : True := h\n")
        import subprocess
        subprocess.run([str(LEAN),"-o",str(self.path/"OriginalConsumer.olean"),str(src)],cwd=self.path,check=True,capture_output=True,text=True,env={**os.environ,"LEAN_PATH":str(self.path)})
        blob=hashlib.sha1(b"blob "+str(src.stat().st_size).encode()+b"\0"+src.read_bytes()).hexdigest()
        t=task("mismatch","True",attempts=[candidate("direct","prove","by trivial")],consumer={"name":"original","target":"False","application":"original {proof}"},source={"path":str(src),"git_blob":blob,"reference":"test"})
        t["imports"]=["Lean","OriginalConsumer"]
        r=self.execute(t)
        self.assertEqual(r["status"],"KERNEL_PROOF_ONLY")
        self.assertNotEqual(r["status"],"KERNEL_OK_CONSUMER_EXACT")

    def test_content_hash_reuses_unchanged_attempt_not_changed_one(self):
        t=task("reuse","True",attempts=[candidate("direct","prove","by trivial")])
        first=self.execute(t)
        second=self.execute(t)
        self.assertEqual(first["status"],"KERNEL_PROOF_ONLY")
        self.assertTrue(second["reused"])
        t["attempts"][0]["proof"]="by exact True.intro"
        third=self.execute(t)
        self.assertFalse(third.get("reused",False))
        self.assertEqual(third["status"],"KERNEL_PROOF_ONLY")

    def test_source_mismatch_blocks(self):
        src=self.path/"wrong.lean"; src.write_text("theorem wrong : True := by trivial")
        r=self.execute(task("wrong_source","True",attempts=[candidate("direct","prove","by trivial")],
            source={"path":str(src),"git_blob":"0"*40,"reference":"test"}))
        self.assertEqual(r["status"],"BLOCKED_SOURCE_MISMATCH")

if __name__ == "__main__": unittest.main()
