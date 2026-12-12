"""Generate a global work queue; does not execute agents or certify proofs."""
import argparse
import hashlib
import json
from pathlib import Path
from final_root_evidence_collector import collect
from final_root_evaluator import evaluate
from final_root_independent_validator import validate

def role(key):
    if any(s in key for s in ("INDEX","COVERAGE","CURSOR","ARTIFACT","HISTORY","REGISTRY")):
        return "RECOVERY"
    if any(s in key for s in ("KERNEL","SORRY","ADMIT","AXIOM","CIRCULAR")):
        return "FORMAL_VALIDATION"
    if any(s in key for s in ("EXTERNAL","CERTIFICATE","CERTIFIED","PROMOTION")):
        return "INDEPENDENT_REVIEW"
    if key in ("FINAL_ROOT","CLOSED_GLOBAL","GLOBAL_STATE","MANUAL_OVERRIDE"):
        return "GLOBAL_GOVERNANCE"
    return "MATHEMATICAL_RESEARCH"

def plan(contract, evidence, integrity):
    evaluation = evaluate(contract,evidence)
    jobs = []
    for key, record in sorted(evaluation["parameters"].items()):
        identity = json.dumps([evidence.get("snapshot"),key,record["target"]],sort_keys=True)
        job_id = hashlib.sha256(identity.encode()).hexdigest()
        assigned = role(key)
        jobs.append({"id":job_id,"parameter":key,"target":record["target"],
                     "observed":record["observed"],"evidence_state":record["state"],
                     "integrity":integrity["parameters"].get(key),
                     "required_role":assigned,"assigned_agent":None,
                     "status":"BLOCKED_PENDING_EVIDENCE" if record["state"]=="NEITHER" else "REVIEW_REQUIRED",
                     "depends_on":[],"dependency_status":"NOT_RESOLVED",
                     "priority":0 if record["state"]=="BOTH" else 1 if record["state"]=="CLAIMED_MISMATCH" else 2,
                     "independent_review_required":True})
    jobs.sort(key=lambda j:(j["priority"],j["parameter"]))
    return {"FINAL_ROOT":None,"execution_status":"PLAN_ONLY","snapshot":evidence.get("snapshot"),
            "jobs":jobs,"job_count":len(jobs),"promotion_authorized":False}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--root",type=Path,default=Path("."))
    a=p.parse_args()
    root=a.root.resolve()
    contract=json.loads((root/"docs/FINAL_ROOT_CLOSURE_CONTRACT.json").read_text())
    evidence=collect(root/"docs/FINAL_ROOT_RECOVERY_INDEX.json")
    print(json.dumps(plan(contract,evidence,validate(evidence,root)),indent=2))

if __name__=="__main__":
    main()
