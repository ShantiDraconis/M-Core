#!/usr/bin/env python3
"""SGD v6 operational first slice: discover, refute graph entailment, generate Lean,
verify, learn. Finite mathematical engines are explicitly not terminal proofs."""
import argparse,json,pathlib
from SGD.Engines.dependency_engine import load_graph,select_candidates
from SGD.Engines.theorem_genesis import discover_all_directed,synthesize_transport
from SGD.Engines.certification import verify
from SGD.Engines.learning_engine import integrate_generated_certificate
def run(a):
    out=pathlib.Path(a.out);out.mkdir(parents=True,exist_ok=True)
    cfg=json.loads(pathlib.Path(a.config).read_text());g=load_graph(a.config)
    pending,candidates=select_candidates(a.db,a.ledger)
    routes=discover_all_directed(g)
    found=[r for r in routes if r["path"] is not None]
    generated=[];certificates=[]
    for r in found:
        # Only discovered transitive chains, not a rerun of individual known edges.
        if len(r["path"])<2:continue
        x,y=r["source"],r["target"];name=f"SGDRoute{x}_{y}"
        f=out/(name+".lean");f.write_text(synthesize_transport(g,x,y,cfg["imports"]))
        generated.append(str(f))
        if a.verify:
            c=verify(f,f"SGDGenerated.route_{x}_{y}",a.lean_path,a.lean_bin,out,dependency_fingerprint=a.dependency_fingerprint,reuse=a.reuse)
            certificates.append(c)
            integrate_generated_certificate(c,out/"verified_knowledge.jsonl",out/"investigative.jsonl")
    report={"current_pending":pending,"selected_candidates":len(candidates),"top_candidates":candidates[:20],"directed_routes":len(routes),"reachable":len(found),"graph_separating_valuations":len(routes)-len(found),"generated_transitive_terms":len(generated),"generated_files":generated,"certificates":certificates,"terminal_discharge":0,"scope":"graph candidate selection, exact propositional separating models and generated proof terms in imported model; not universal problem solutions"}
    (out/"RUN_REPORT.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
    return report
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--config",required=True);p.add_argument("--db",required=True);p.add_argument("--ledger",required=True);p.add_argument("--out",required=True);p.add_argument("--verify",action="store_true");p.add_argument("--lean-path",default="");p.add_argument("--lean-bin",default=".");p.add_argument("--dependency-fingerprint");p.add_argument("--reuse",action="store_true")
    a=p.parse_args();print(json.dumps(run(a),ensure_ascii=False,indent=2))
