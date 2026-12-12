"""Evaluate recorded evidence claims; never issue mathematical certificates."""
import argparse
import json
from pathlib import Path

def evaluate(contract, evidence):
    targets = {}
    for group in contract["targets"].values():
        targets.update(group)
    results = {}
    for key, target in targets.items():
        record = evidence.get("parameters", {}).get(key, {})
        if not isinstance(record, dict):
            record = {}
        value = record.get("value")
        refs = record.get("references")
        if record.get("conflict") is True:
            state = "BOTH"
        elif value is None or not isinstance(refs, list) or not refs or not all(isinstance(x,str) and x.strip() for x in refs):
            state = "NEITHER"
        elif type(value) is type(target) and value == target:
            state = "CLAIMED_MATCH"
        elif isinstance(target,float) and type(value) in (int,float) and value == target:
            state = "CLAIMED_MATCH"
        else:
            state = "CLAIMED_MISMATCH"
        results[key] = {"target":target,"observed":value,"state":state}
    # References are not themselves proof validation. No self-attested
    # manifest can promote FINAL_ROOT or certify a theorem.
    return {"FINAL_ROOT":None,"verification":"INDEPENDENT_VALIDATION_REQUIRED",
            "snapshot":evidence.get("snapshot"),
            "parameter_count":len(results),
            "counts":{s:sum(r["state"]==s for r in results.values()) for s in ("BOTH","NEITHER","CLAIMED_MATCH","CLAIMED_MISMATCH")},
            "parameters":results}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--contract",default="docs/FINAL_ROOT_CLOSURE_CONTRACT.json")
    p.add_argument("--evidence",required=True)
    args=p.parse_args()
    print(json.dumps(evaluate(json.loads(Path(args.contract).read_text()),json.loads(Path(args.evidence).read_text())),indent=2))

if __name__=="__main__":
    main()
