#!/usr/bin/env python3
"""Fail-closed structural preflight. Does not certify Lean proofs."""
import json, sys
from pathlib import Path

def main():
    p = Path(sys.argv[1] if len(sys.argv)>1 else "Audit/TERMINAL_OBLIGATION_GATE.json")
    d = json.loads(p.read_text())
    records = d["records"]
    controls = d["controls"]
    if len(records)!=14 or len({r["field"] for r in records})!=14 or len(set(controls))!=10:
        raise SystemExit("INVALID_REGISTRY")
    for r in records:
        if not all(type(r.get(k)) is bool for k in controls):
            raise SystemExit("INVALID_CONTROL: "+r["field"])
        if r.get("terminal_verified") or r.get("witness_certified") or any(r[k] for k in controls):
            raise SystemExit("EXTERNAL_EVIDENCE_REVIEW_REQUIRED: "+r["field"])
        print(r["field"], "OPEN", r["type"])
    print("STRUCTURAL_PREFLIGHT_PASS")
    print("FINAL_ROOT_MATH NOT_VERIFIED")
    return 2
if __name__ == "__main__":
    sys.exit(main())
