"""Unified entrypoint. Never certify incomplete inventory or unverified proofs."""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"

def main():
    index = json.loads((DOCS / "FINAL_ROOT_RECOVERY_INDEX.json").read_text())
    subprocess.run([sys.executable, str(ROOT / "scripts/final_root_lookup.py"), "--build"], cwd=ROOT, check=True)
    blockers = []
    if index["repositories_started"] != index["repositories"]:
        blockers.append("Repository enumeration incomplete")
    if index.get("pagination_pending", True):
        blockers.append("Branch pagination incomplete")
    for key in ("source_recovery_complete", "certificate_recovery_complete", "dependency_resolution_complete"):
        if index.get(key) is not True:
            blockers.append(key)
    if blockers:
        print(json.dumps({"FINAL_ROOT": None, "blockers": blockers}, indent=2))
        return 2
    kernel = ROOT / "atk-kernel"
    subprocess.run(["lake", "build", "ATK.ClosedMathGate"], cwd=kernel, check=True)
    print(json.dumps({"build": "SUCCESS", "FINAL_ROOT": None, "next": "Independent exact statement and transitive axiom verification required"}))
    return 3

if __name__ == "__main__":
    sys.exit(main())
