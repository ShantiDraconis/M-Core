"""Read-only, typed historical candidate selection; no ledger mutation."""
from pathlib import Path
import json,sqlite3
from .discovery import Node,Edge,ProofGraph,prioritize
def load_graph(path):
    d=json.loads(Path(path).read_text())
    return ProofGraph([Node(**n) for n in d["nodes"]],[Edge(**e) for e in d["edges"]])
def select_candidates(db_path,ledger_dir):
    rows=[x for p in Path(ledger_dir).glob("rows_*.json") for x in json.loads(p.read_text())]
    pending={o["id"]:o for o in rows if o["validation"]=="UNVERIFIED"}
    db=sqlite3.connect(f"file:{Path(db_path).resolve()}?mode=ro",uri=True)
    result={}
    for n,count in db.execute("SELECT ledger_id,count(*) FROM name_candidate GROUP BY ledger_id"):
        if n in pending:result[n]={"id":n,"hypothesis":pending[n]["hypothesis"],"lexical_hits":count,"exact_atlas_hits":0}
    for n,count in db.execute("SELECT ledger_id,count(*) FROM lexical_candidate GROUP BY ledger_id"):
        if n in pending:
            q=result.setdefault(n,{"id":n,"hypothesis":pending[n]["hypothesis"],"lexical_hits":0,"exact_atlas_hits":0})
            q["exact_atlas_hits"]=count
    db.close()
    for x in result.values():
        x["score_exact"]=str(prioritize(1,x["lexical_hits"],1,x["exact_atlas_hits"]*2,1,0))
        x["status"]="CANDIDATE_NOT_PROOF"
    from fractions import Fraction
    return len(pending),sorted(result.values(),key=lambda x:(-Fraction(x["score_exact"]),x["id"]))
