"""Replay real mathematical DAG, with original historical consumers."""
import json,pathlib,os
from dag_synthesis import environment_pin, run_graph
from research_engine import git_blob,sha
W=pathlib.Path(os.environ.get("MCORE_WORKSPACE",str(pathlib.Path(__file__).resolve().parent.parent))).resolve()
OUT=pathlib.Path(os.environ.get("MCORE_DAG_OUTPUT",str(pathlib.Path(__file__).resolve().parent))).resolve()
OUT.mkdir(parents=True,exist_ok=True)
base=W/"root_round16";mathlib=W/"modern16/mathlib435"
paths=[base,mathlib/".lake/build/lib/lean",*sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean"))]
lean=W/"modern16/lean-4.35.0-linux/bin/lean"
pin=environment_pin(lean,paths)
source=base/"ATK/AtaqueRH.lean"
origin={"path":str(source),"git_blob":git_blob(source),"module":"ATK.AtaqueRH",
        "artifact_sha256":sha(source.with_suffix(".olean")),"reference":"Historical blob eeae0b1744d0a12f023b74b2a96ae9b79ebd50e3"}
def n(i,t,imports,deps,proof,**kw):
    return dict(id=i,pin=pin["fingerprint"],target=t,imports=imports,dependencies=deps,
        attempts=[{"polarity":"prove","proof":proof}],**kw)
A="ATK.Round17.";F="ATK.FechamentoO1.N"; right=A+"weightedRight";left=A+"weightedLeft"
nodes=[
 n("hardy804","ATK.AtaqueRH.TrocasInfinitas",["ATK.AtaqueRH","ATK.Round15.HardyDischarge"],[],
   "ATK.Round15.row804_exact", source=origin,
   consumer={"name":"ATK.AtaqueRH.hardy_of_trocas","target":"ATK.AtaqueRH.Hardy","application":"ATK.AtaqueRH.hardy_of_trocas {proof}"}),
 n("sign805","ATK.AtaqueRH.SinalNegativo",["ATK.AtaqueRH"],["hardy804"],"""by
  obtain ⟨a, b, ha, hab, hs⟩ := {{hardy804}} 1
  rcases (mul_neg_iff.mp hs) with h | h
  · exact ⟨b, lt_of_lt_of_le zero_lt_one (ha.trans hab), h.2⟩
  · exact ⟨a, lt_of_lt_of_le zero_lt_one ha, h.1⟩""",source=origin,
   consumer={"name":"ATK.AtaqueRH.zero_de_sinalNegativo","target":"ATK.AtaqueRH.zerosReta.Nonempty","application":"ATK.AtaqueRH.zero_de_sinalNegativo {proof}"}),
 n("right_density",f"∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun T : ℝ => {right} (1/2 + δ) T / ({F} T : ℝ)) Filter.atTop (nhds 0)",["ATK.Round17.WeightedBohrLandau"],[],A+"weighted_right_density"),
 n("reflection",f"∀ δ T : ℝ, {right} (1/2 + δ) T = {left} (1/2 - δ) T",["ATK.Round17.WeightedReflection"],[],A+"weighted_reflection"),
 n("bilateral",f"∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun T : ℝ => ({right} (1/2 + δ) T + {left} (1/2 - δ) T) / ({F} T : ℝ)) Filter.atTop (nhds 0)",[],["right_density","reflection"],"""by
  intro δ hδ
  have h := {{right_density}} δ hδ
  convert h.add h using 1
  · ext T
    rw [← {{reflection}} δ T, add_div]
  · simp"""),
 n("missing","True",[],["not_present"],"by trivial"),
 n("wrong_pin","True",[],[],"by trivial"),
]
nodes[-1]["pin"]="wrong"
graph={"pin":pin,"nodes":nodes,"scope":"replay existing certified mathematical outputs; no new ledger closes"}
(OUT/"actual_graph.json").write_text(json.dumps(graph,indent=2,ensure_ascii=False)+"\n")
result=run_graph(nodes,lean=lean,search_paths=paths,store=OUT/"actual_run",pin=pin,timeout=60)
print(json.dumps({k:v["status"] for k,v in result["nodes"].items()},indent=2))
