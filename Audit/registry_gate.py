#!/usr/bin/env python3
"""Read-only canonical registry preflight; no Lean build or certification promotion."""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)
def read(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))
def require(condition, message):
    if not condition:
        raise ValueError(message)
def verify_source(s):
    commit, blob, path, line = (s[k] for k in ("commit_sha", "blob_sha", "arquivo_origem", "linha"))
    require(s["repo_origem"] == "ShantiDraconis/M-Core", "external source requires separate audit")
    require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (commit, blob)), "invalid SHA")
    require(git("rev-parse", commit + ":" + path).decode().strip() == blob, "blob mismatch")
    require(type(line) is int and 0 < line <= len(git("show", commit + ":" + path).splitlines()), "invalid source line")
    return True
def main():
    ledger = read("docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json")["fields"]
    gate = read("Audit/TERMINAL_OBLIGATION_GATE.json")
    controls = ("provenance_verified","signature_elaborated","inhabitant_found","semantic_fidelity_verified","premises_discharged","transitive_axioms_verified","circularity_excluded","dependency_closure_verified","reproducible_build_verified","certificate_verified")
    require(len(gate["controls"]) == 10 and set(gate["controls"]) == set(controls), "invalid controls")
    rows = {r["field"]: r for r in gate["records"]}
    require(len(ledger) == len(rows) == len(gate["records"]) == 14 and {r["field"] for r in ledger} == set(rows), "invalid terminal fields")
    result = []
    for i, f in enumerate(ledger, 1):
        oid = f"OBL-{i:02d}"
        path = "FINAL_ROOT/" + oid + ".json"
        o = read(path)
        r = rows[f["field"]]
        require(o["identidade"]["id"] == oid and o["identidade"]["caminho_canonico"] == path, "identity mismatch " + oid)
        require(o["obrigacao"]["enunciado_exato"] == o["tipo_terminal_recuperado"] == f["type"] == r["type"], "type mismatch " + oid)
        require(all(type(r.get(k)) is bool for k in (*controls,"terminal_verified","witness_certified")), "invalid boolean " + oid)
        sources = []
        for s in o["fontes"]:
            try:
                verify_source(s)
                sources.append({"source":s,"verified":True})
            except (ValueError, KeyError, subprocess.CalledProcessError) as e:
                sources.append({"source":s,"verified":False,"error":str(e)})
        missing = [k for k in controls if not r[k]]
        result.append({"id":oid,"field":f["field"],"type":f["type"],"sources":sources,"provenance_preflight":bool(sources) and all(s["verified"] for s in sources),"missing_controls":missing,"gate_declared_verified":not missing and r["terminal_verified"] and r["witness_certified"]})
    n = sum(r["provenance_preflight"] for r in result)
    declared = sum(r["gate_declared_verified"] for r in result)
    print(json.dumps({"terminal_objects":len(result),"provenance_preflight_passed":n,"provenance_pending_pct":round(100*(14-n)/14,4),"gate_declared_verified":declared,"terminal_pending_pct":round(100*(14-declared)/14,4),"kernel_executed":False,"final_root_math":"NOT_VERIFIED","records":result},indent=2,ensure_ascii=False))
    return 0 if n == 14 else 30
if __name__ == "__main__":
    raise SystemExit(main())
