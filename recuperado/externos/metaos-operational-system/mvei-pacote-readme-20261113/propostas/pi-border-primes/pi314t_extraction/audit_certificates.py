#!/usr/bin/env python3
from __future__ import annotations
import argparse, hashlib, json
from pathlib import Path

def audit(manifest:dict, certs:list[dict])->dict:
    objects=manifest["objects"]; bykey={o["key"]:o for o in objects}; seen=set(); errors=[]
    for c in certs:
        k=c.get("source_name")
        if k in seen: errors.append(f"duplicate certificate: {k}"); continue
        seen.add(k)
        if k not in bykey: errors.append(f"certificate not in manifest: {k}"); continue
        m=bykey[k]
        if c.get("bytes_seen") != m.get("size"): errors.append(f"size mismatch: {k}")
        if c.get("status") != "GREEN": errors.append(f"non-green object: {k}")
        counts=c.get("digit_counts",{})
        if sum(counts.get(str(i),-1) for i in range(10)) != c.get("digits_seen"): errors.append(f"count mismatch: {k}")
    missing=sorted(set(bykey)-seen)
    if missing: errors.append(f"missing certificates: {len(missing)}")
    payload={"manifest_objects":len(objects),"certificates":len(certs),"missing":len(missing),"errors":errors}
    payload["audit_sha256"]=hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    payload["status"]="GREEN" if not errors else "RED"
    return payload

def main():
    p=argparse.ArgumentParser(); p.add_argument("manifest"); p.add_argument("certificates",nargs="+"); a=p.parse_args()
    m=json.loads(Path(a.manifest).read_text()); cs=[json.loads(Path(x).read_text()) for x in a.certificates]
    print(json.dumps(audit(m,cs),indent=2,sort_keys=True))
if __name__=="__main__": main()
