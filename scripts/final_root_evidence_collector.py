"""Collect index-level claims, not mathematical proof certificates."""
import argparse
import hashlib
import json
from pathlib import Path

def collect(path):
    raw = path.read_bytes()
    index = json.loads(raw)
    digest = hashlib.sha256(raw).hexdigest()
    parameters = {}
    def record(key, value, field):
        parameters[key] = {"value":value,"references":[f"{path}#/{field};sha256={digest}"]}
    # A false completeness flag establishes a reported blocker, not a count.
    for field, key in (("source_recovery_complete","CLOSED_INDEX"),
                       ("dependency_resolution_complete","CLOSED_DEPENDENCY")):
        if index.get(field) is False:
            record(key,False,field)
    if index.get("source_recovery_complete") is False:
        record("OPEN_INDEX",True,"source_recovery_complete")
        record("INDEX_COMPLETENESS","PARTIAL","source_recovery_complete")
    if index.get("certificate_recovery_complete") is False:
        # Recovery is distinct from validity or external acceptance.
        pass
    cursor = index.get("cursor_control",{})
    if type(cursor.get("pending")) is int and cursor["pending"] >= 0:
        record("UNRESOLVED_CURSORS",cursor["pending"],"cursor_control/pending")
    return {"snapshot":{"index_sha256":digest,"scope":"index file only; account snapshot not established"},
            "parameters":parameters,
            "inventory":{k:index.get(k) for k in ("repositories","branch_entries","proof_structure_coverage","logical_signature_coverage","source_recovery_complete","certificate_recovery_complete","dependency_resolution_complete")},
            "limitations":["Index assertions are not independently verified.","No proof or certificate is inferred from lexical hits.","Unmapped parameters remain unknown."]}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--index",type=Path,default=Path("docs/FINAL_ROOT_RECOVERY_INDEX.json"))
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=json.dumps(collect(a.index),indent=2)
    if a.output:
        a.output.write_text(result+"\n")
    else:
        print(result)

if __name__=="__main__":
    main()
