"""Validate local artifact references; integrity is not mathematical validity."""
import argparse
import hashlib
import json
import re
from pathlib import Path

REF = re.compile(r"^(.+?)#(/[^;]*);sha256=([0-9a-f]{64})$")

def check_reference(reference, root, expected):
    if not isinstance(reference,str):
        return "INVALID_REFERENCE"
    m = REF.fullmatch(reference)
    if not m:
        return "UNSUPPORTED_REFERENCE"
    path = (root / m[1]).resolve()
    if not path.is_relative_to(root):
        return "OUTSIDE_ROOT"
    try:
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != m[3]:
            return "HASH_MISMATCH"
        value = json.loads(raw)
        for part in m[2][1:].split("/"):
            part = part.replace("~1","/").replace("~0","~")
            value = value[int(part)] if isinstance(value,list) else value[part]
    except (OSError, ValueError, KeyError, IndexError, TypeError):
        return "UNREADABLE_OR_MISSING"
    if type(value) is type(expected) and value == expected:
        return "DIRECT_VALUE_MATCH"
    return "SOURCE_PRESENT_MAPPING_REQUIRES_REVIEW"

def validate(evidence, root):
    root = root.resolve()
    results = {}
    for key, record in evidence.get("parameters",{}).items():
        if not isinstance(record,dict):
            results[key] = {"status":"INVALID_RECORD"}
            continue
        refs = record.get("references",[])
        if not isinstance(refs,list):
            refs = []
        checks = [check_reference(r,root,record.get("value")) for r in refs]
        results[key] = {"reference_checks":checks,
                        "conflict_reported":record.get("conflict") is True,
                        "mathematical_status":"NOT_VERIFIED"}
    return {"FINAL_ROOT":None,"scope":"artifact integrity only",
            "parameters":results,"promotion_authorized":False}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--evidence",type=Path,required=True)
    p.add_argument("--root",type=Path,default=Path("."))
    a=p.parse_args()
    print(json.dumps(validate(json.loads(a.evidence.read_text()),a.root),indent=2))

if __name__=="__main__":
    main()
