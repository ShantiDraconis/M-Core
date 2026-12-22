#!/usr/bin/env python3
import hashlib, json, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "dist" / "axiomatic-signature-registry"

FILES = [
    "cross-problem-evidence/data/producers_verified.json",
    "cross-problem-evidence/ledger_evidence_publication_verified.json",
    "cross-problem-evidence/analysis/verified_structure_metrics.json",
    "cross-problem-evidence/analysis/source_coverage.json",
    "cross-problem-evidence/analysis/signature_edge_coverage.json",
    "cross-problem-evidence/certificates/AXM-CROSS-SIGNATURE-001.json",
    "cross-problem-evidence/discovery/link_graph.json",
    "cross-problem-evidence/discovery/obligations.json",
    "cross-problem-evidence/discovery/domain_boundaries.json",
    "cross-problem-evidence/discovery/proof_search_queue.json",
    "cross-problem-evidence/discovery/formalization_plan.json",
    "cross-problem-evidence/discovery/certification_manifest.json",
    "cross-problem-evidence/discovery/formal_source_index.json",
]
DIRS = [
    "cross-problem-evidence/registry/open",
    "cross-problem-evidence/registry/domains",
]

def sha256(path: Path) -> str:
    h=hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1<<20), b""):
            h.update(chunk)
    return h.hexdigest()

def copy_file(rel: str):
    src=ROOT/rel
    dst=OUT/rel
    dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(src,dst)

def main():
    # Regenerate discovery products from the current registry so the export
    # never ships stale links, boundaries, formalization plans, or certificates.
    for script in [
        "cross-problem-evidence/discovery/evidence_linker.py",
        "cross-problem-evidence/discovery/discovery_guard.py",
        "cross-problem-evidence/discovery/formalization_plan.py",
        "cross-problem-evidence/discovery/certify_discovery.py",
    ]:
        subprocess.run([sys.executable, str(ROOT/script)], cwd=ROOT, check=True)

    if OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir(parents=True)

    copied=[]
    for rel in FILES:
        copy_file(rel)
        copied.append(rel)

    for d in DIRS:
        src=ROOT/d
        for p in sorted(src.rglob("*")):
            if p.is_file():
                rel=str(p.relative_to(ROOT))
                copy_file(rel)
                copied.append(rel)

    manifest={
        "schema":"axiomatic.registry-export.v1",
        "source_policy":"source-verified core plus fail-closed registry seeds; exploratory declared producer matrix excluded",
        "certificate":"AXM-CROSS-SIGNATURE-001",
        "files":[
            {"path":rel,"sha256":sha256(OUT/rel)}
            for rel in sorted(copied)
        ]
    }
    (OUT/"MANIFEST.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps({"exported":len(copied),"manifest":str(OUT/"MANIFEST.json")},indent=2))

if __name__=="__main__":
    main()
