#!/usr/bin/env python3
import json, re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
LEDGER=ROOT/"cross-problem-evidence"/"ledger_evidence_math.json"
REG=ROOT/"cross-problem-evidence"/"registry"/"open"

def main():
    ledger=json.loads(LEDGER.read_text())
    expected={r["id"] for r in ledger["records"]}
    found=set()
    locations={}
    for p in REG.rglob("*.yaml"):
        if p.name=="index.yaml":
            continue
        text=p.read_text()
        m=re.search(r"^ledger_ref:\s*([^\n#]+)",text,re.M)
        if m:
            rid=m.group(1).strip().strip('"')
            found.add(rid)
            locations[rid]=str(p.relative_to(ROOT))
    missing=sorted(expected-found)
    if missing:
        raise SystemExit(f"ledger evidence missing from registry/open: {missing}")
    print("LEDGER_REGISTRY_GUARD GREEN")
    print("ledger_records",len(expected),"mirrored",len(expected & found))
    for rid in sorted(expected):
        print(rid,"=>",locations[rid])

if __name__=="__main__":
    main()
