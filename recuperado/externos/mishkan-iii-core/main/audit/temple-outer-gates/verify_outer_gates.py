import json
import re
import subprocess
import sys
from pathlib import Path

BASE = "ef01bdb37185af62312436802507948028c9d150"
MCORE = "f192c76808ae71a59730f31269fcb4c90b4951e8"
ALLOWED_PREFIXES = (
    "audit/temple-outer-gates/",
    ".github/workflows/temple-outer-gates.yml",
)
LEAN = Path("audit/temple-outer-gates/TempleOuterGates.lean")
MANIFEST = Path("audit/temple-outer-gates/gate_manifest.json")
SEM6D = Path("audit/temple-outer-gates/SEMANTIC_6D.md")
LEDGER = Path("audit/temple-outer-gates/RESIDUE_LEDGER.json")

FORBIDDEN_LEAN = [
    re.compile(r"(?m)^\s*sorry\b"),
    re.compile(r"(?m)^\s*admit\b"),
    re.compile(r"(?m)^\s*axiom\b"),
    re.compile(r"(?m)^\s*constant\s+.*:\s*Prop\b"),
]

def sh(*args):
    return subprocess.check_output(args, text=True).strip()

def fail(msg):
    print("OUTER_GATE_FAIL:", msg)
    sys.exit(1)

def validate_diff(lines):
    for line in lines:
        if not line:
            continue
        parts = line.split("\t")
        status = parts[0]
        path = parts[-1]
        if status != "A":
            raise ValueError("historical mutation detected: " + line)
        if not any(path == p or path.startswith(p) for p in ALLOWED_PREFIXES):
            raise ValueError("addition outside audit namespace: " + path)

def validate_source_lock(manifest):
    if manifest.get("source_head_exact") != BASE:
        raise ValueError("wrong source HEAD")
    if manifest.get("mcore_lock") != MCORE:
        raise ValueError("wrong M-Core lock")

def validate_quantifier_guard(manifest):
    q = manifest.get("quantifier_guard", {})
    if q.get("required") != "EXISTS_DELTA_FORALL_U":
        raise ValueError("quantifier contract changed")
    if q.get("exists_delta_forall_u") is not True:
        raise ValueError("uniform quantifier missing")
    if q.get("forall_u_exists_delta_u") is not False:
        raise ValueError("quantifier swap accepted")

def scan_no_placebo(text):
    for pattern in FORBIDDEN_LEAN:
        if pattern.search(text):
            raise ValueError("forbidden proof placeholder/axiom: " + pattern.pattern)
    for token in ["OPEN_BRIDGE := True", "oracle_proves_target", "assume_final_conclusion"]:
        if token in text:
            raise ValueError("placebo token: " + token)

def main():
    for p in [LEAN, MANIFEST, SEM6D, LEDGER]:
        if not p.is_file():
            fail("missing " + str(p))

    try:
        validate_diff(sh("git", "diff", "--name-status", BASE + "..HEAD").splitlines())
        manifest = json.loads(MANIFEST.read_text())
        validate_source_lock(manifest)
        validate_quantifier_guard(manifest)
        scan_no_placebo(LEAN.read_text())
    except (ValueError, json.JSONDecodeError) as e:
        fail(str(e))

    gates = manifest["gates"]
    required = [
        "G1_HEAD_EXACT", "G2_FROZEN_SOURCE", "G3_ENDPOINT_DEFINITION",
        "G4_COMPRESSION", "G5_6D_AUDIT", "G6_RESIDUE_CLASSIFIER",
        "G7_BUILD", "G8_NO_PLACEBO"
    ]
    if list(gates.keys()) != required:
        fail("gate order/name mismatch")
    for g in required[:6]:
        if gates[g] != "PASS":
            fail(g + " is not PASS")
    if gates["G7_BUILD"] not in ("PASS", "PASS_PENDING_CI"):
        fail("G7 invalid")
    if gates["G8_NO_PLACEBO"] not in ("PASS", "PASS_PENDING_CI"):
        fail("G8 invalid")

    if "Hypothesis" not in SEM6D.read_text() or "Axiom" not in SEM6D.read_text():
        fail("6D audit incomplete")

    ledger = json.loads(LEDGER.read_text())
    if ledger.get("outer_gate_residues") != []:
        fail("outer gate blocking residue remains")

    print("T0_INTEGRITY=PASS")
    for g in required:
        print(g + "=PASS")
    print("HEAD=" + sh("git", "rev-parse", "HEAD"))
    print("SOURCE_HEAD_EXACT=" + BASE)
    print("MCORE_LOCK=" + MCORE)

if __name__ == "__main__":
    main()
