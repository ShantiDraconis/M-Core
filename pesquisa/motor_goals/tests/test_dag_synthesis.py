import json, os, pathlib, subprocess, tempfile, unittest
from dag_synthesis import environment_pin, run_graph
from research_engine import git_blob, sha

LEAN=pathlib.Path(os.environ.get("LEAN_BIN","../modern16/lean-4.35.0-linux/bin/lean")).resolve()

def node(id,target="True",deps=(),attempts=None,**kw):
    return dict(id=id,pin="TEST",target=target,dependencies=list(deps),imports=["Lean"],
        attempts=attempts or [{"proof":"by trivial","polarity":"prove"}],**kw)

class DagTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.root=pathlib.Path(self.tmp.name)
        self.pin=environment_pin(LEAN,[])
    def tearDown(self): self.tmp.cleanup()
    def run_nodes(self,nodes,paths=(),pin=None):
        pin=pin or environment_pin(LEAN,paths)
        for n in nodes:
            if n["pin"]=="TEST": n["pin"]=pin["fingerprint"]
        return run_graph(nodes,lean=LEAN,search_paths=paths,store=self.root/"store",pin=pin,timeout=20)
    def status(self,r,k): return r["nodes"][k]["status"]

    def test_real_typed_composition_and_unique_modules(self):
        nodes=[node("combine","True ∧ (2 : Nat) = 2",["a","b"],[
          {"proof":"⟨{{a}}, {{b}}⟩","polarity":"prove"}]),
          node("a"),node("b","(2 : Nat) = 2",attempts=[{"proof":"rfl","polarity":"prove"}])]
        r=self.run_nodes(nodes)
        self.assertEqual(self.status(r,"combine"),"KERNEL_PROOF_ONLY")
        self.assertEqual(len({r["nodes"][k]["module"] for k in ["a","b","combine"]}),3)
        self.assertFalse(r["ledger_auto_update"])
        self.assertLess(r["order"].index("a"),r["order"].index("combine"))
    def test_cycle_rejected(self):
        with self.assertRaisesRegex(ValueError,"cycle"):
            self.run_nodes([node("a",deps=["b"]),node("b",deps=["a"])])
    def test_missing_dependency_blocks(self):
        r=self.run_nodes([node("a",deps=["missing"])])
        self.assertEqual(self.status(r,"a"),"BLOCKED_MISSING_DEPENDENCY")
    def test_failed_or_refuted_dependency_blocks(self):
        r=self.run_nodes([node("a","False",attempts=[{"proof":"by assumption","polarity":"prove"}]),
            node("b","False",attempts=[{"proof":"by simp","polarity":"refute"}]),
            node("x",deps=["a"]),node("y",deps=["b"])])
        self.assertEqual(self.status(r,"a"),"OPEN")
        self.assertEqual(self.status(r,"b"),"KERNEL_REFUTED_EXACT")
        self.assertEqual(self.status(r,"x"),"BLOCKED_FAILED_DEPENDENCY")
        self.assertEqual(self.status(r,"y"),"BLOCKED_FAILED_DEPENDENCY")
    def test_bad_pin_blocks(self):
        a=node("a"); a["pin"]="wrong"
        self.assertEqual(self.status(self.run_nodes([a]),"a"),"BLOCKED_PIN_MISMATCH")
    def test_undeclared_reference_blocks(self):
        r=self.run_nodes([node("a",attempts=[{"proof":"{{missing}}","polarity":"prove"}])])
        self.assertEqual(self.status(r,"a"),"OPEN")
    def test_cache_reuses_failure_and_success_changes_key(self):
        a=node("a"); r=self.run_nodes([a]); self.assertFalse(r["nodes"]["a"]["reused"])
        self.assertTrue(self.run_nodes([a])["nodes"]["a"]["reused"])
        b=node("b","False",attempts=[{"proof":"by assumption","polarity":"prove"}])
        self.assertFalse(self.run_nodes([b])["nodes"]["b"]["reused"])
        self.assertTrue(self.run_nodes([b])["nodes"]["b"]["reused"])
        a["attempts"][0]["proof"]="by exact True.intro"
        self.assertFalse(self.run_nodes([a])["nodes"]["a"]["reused"])
    def test_exact_consumer_replay_and_artifact_tamper(self):
        imp=self.root/"source";imp.mkdir()
        src=imp/"Original.lean";src.write_text("theorem consume (h : True) : True ∧ True := ⟨h,h⟩\n")
        subprocess.run([str(LEAN),"-o",str(imp/"Original.olean"),str(src)],cwd=imp,
                       check=True,capture_output=True,text=True)
        a=node("a",source={"path":str(src),"git_blob":git_blob(src),"module":"Original",
             "artifact_sha256":sha(imp/"Original.olean")},
               consumer={"name":"consume","target":"True ∧ True","application":"consume {proof}"})
        a["imports"].append("Original")
        pin=environment_pin(LEAN,[imp]);r=self.run_nodes([a],[imp],pin)
        self.assertEqual(self.status(r,"a"),"KERNEL_OK_CONSUMER_EXACT")
        src.write_text("theorem consume (h : True) : True := h\n")
        self.assertEqual(self.status(self.run_nodes([a],[imp],pin),"a"),"BLOCKED_SOURCE_MISMATCH")
        (imp/"Original.olean").write_bytes(b"invalid")
        self.assertEqual(self.status(self.run_nodes([a],[imp],pin),"a"),"BLOCKED_PIN_MISMATCH")

if __name__=="__main__": unittest.main()
