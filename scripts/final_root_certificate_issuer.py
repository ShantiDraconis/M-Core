"""Certificate readiness reporting. No trusted proof-verification backend yet."""
import argparse
import hashlib
import json
from pathlib import Path
from final_root_evidence_collector import collect
from final_root_evaluator import evaluate
from final_root_independent_validator import validate
from final_root_agent_orchestrator import plan

def readiness(root):
    contract_path=root/"docs/FINAL_ROOT_CLOSURE_CONTRACT.json"
    raw=contract_path.read_bytes()
    contract=json.loads(raw)
    evidence=collect(root/"docs/FINAL_ROOT_RECOVERY_INDEX.json")
    evaluation=evaluate(contract,evidence)
    integrity=validate(evidence,root)
    queue=plan(contract,evidence,integrity)
    blockers=[]
    for key, item in sorted(evaluation["parameters"].items()):
        blockers.append({"parameter":key,"reason":item["state"] if item["state"]!="CLAIMED_MATCH" else "INDEPENDENT_VERIFICATION_REQUIRED"})
    mandatory=["ACCOUNT_SNAPSHOT_VALIDATION","OFFICIAL_STATEMENT_EQUIVALENCE",
               "KERNEL_PROOF_VALIDATION","TRANSITIVE_AXIOM_POLICY",
               "DEPENDENCY_GRAPH_VALIDATION","INDEPENDENT_EXTERNAL_REVIEW",
               "TRUSTED_CERTIFICATE_BACKEND"]
    blockers.extend({"parameter":k,"reason":"NOT_IMPLEMENTED_OR_VERIFIED"} for k in mandatory)
    return {"kind":"READINESS_REPORT_NOT_CERTIFICATE",
            "contract_sha256":hashlib.sha256(raw).hexdigest(),
            "snapshot":evidence["snapshot"],"parameter_count":evaluation["parameter_count"],
            "counts":evaluation["counts"],"integrity":integrity,
            "job_count":queue["job_count"],"blockers":blockers,
            "GLOBAL_CERTIFICATE":None,"FINAL_ROOT":None,
            "FINAL_EXTERNAL_ISSUED":False,"promotion_authorized":False,
            "issuance_status":"BLOCKED"}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--root",type=Path,default=Path("."))
    a=p.parse_args()
    print(json.dumps(readiness(a.root.resolve()),indent=2))

if __name__=="__main__":
    main()
