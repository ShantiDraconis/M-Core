"""V2: FINAL_ROOT is a verified index, never an administrative status."""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"

def inspect():
    index = json.loads((DOCS / "FINAL_ROOT_RECOVERY_INDEX.json").read_text())
    proof_path = index["universal_proof_index"]["path"]
    proof = json.loads((DOCS / proof_path).read_text())
    blockers = []
    if index["repositories_started"] != index["repositories"]:
        blockers.append("Repository enumeration incomplete")
    if index.get("pagination_pending", True):
        blockers.append("Branch pagination incomplete")
    for key in ("source_recovery_complete", "certificate_recovery_complete", "dependency_resolution_complete"):
        if index.get(key) is not True:
            blockers.append(key)
    if proof.get("status") != "VERIFIED":
        blockers.append("Universal proof index not verified")
    batches = {}
    for key in ("proof_structure_batches", "logical_signature_batches"):
        entries = index.get(key, [])
        batches[key] = {"listed": len(entries), "missing": [e["path"] for e in entries if not (DOCS / e["path"]).is_file()]}
        if not entries or batches[key]["missing"]:
            blockers.append(key + " incomplete")
    if proof.get("transverse_declarations", {}).get("semantic_complete") is not True:
        blockers.append("Transverse declaration semantic validation incomplete")
    blockers.append("Concrete V2 verification witness not implemented or checked")
    return {"FINAL_ROOT": "docs/FINAL_ROOT_RECOVERY_INDEX.json",
            "VERIFIED_INDEX": False,
            "FINAL_ROOT_TYPE": "MCore.GlobalVerification.V2.FINAL_ROOT",
            "INDEX": "docs/FINAL_ROOT_RECOVERY_INDEX.json",
            "verification_state": "UNVERIFIED",
            "proof_index": proof_path, "proof_status": proof.get("status"),
            "proof_categories": len(proof.get("categories", [])),
            "proof_structure_coverage": index.get("proof_structure_coverage"),
            "logical_signature_coverage": index.get("logical_signature_coverage"),
            "batches": batches, "blockers": blockers, "verified": False}

def main():
    report = inspect()
    print(json.dumps(report, indent=2), flush=True)
    if "--inspect" in sys.argv:
        return 2 if report["blockers"] else 3
    subprocess.run([sys.executable, str(ROOT / "scripts/final_root_lookup.py"), "--build"], cwd=ROOT, check=True)
    # No certificate issuance until a concrete, independently fixed specification
    # and its kernel-checked witness are connected. Metadata cannot discharge this.
    return 2

if __name__ == "__main__":
    sys.exit(main())
