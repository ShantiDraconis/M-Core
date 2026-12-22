#!/usr/bin/env python3
import hashlib
import json
import pathlib
import sys

CLASSICAL_BASE = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = {"sorryAx"}

def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def fail(msg: str) -> None:
    raise SystemExit(f"EGC_EMIT_RED: {msg}")

def validate(egc: dict) -> None:
    policy = egc.get("policy")
    axioms = set(egc.get("axiomsUsed", []))
    if axioms & FORBIDDEN:
        fail("forbidden axiom present")
    allowed = set() if policy == "constructive" else CLASSICAL_BASE if policy == "classicalOk" else None
    if allowed is None:
        fail(f"unknown policy {policy!r}")
    extra = sorted(axioms - allowed)
    if extra:
        fail("axioms outside policy: " + ",".join(extra))

    firewall = egc.get("firewall", [])
    if not firewall or any(not x.get("passed", False) for x in firewall):
        fail("firewall not fully green")

    proof = egc.get("proofState")
    status = egc.get("status")
    cond = egc.get("conditionalOn", [])
    term_hash = egc.get("termHash")

    if proof == "proved":
        if cond:
            fail("proved with non-empty conditionalOn")
        if term_hash is None:
            fail("proved without termHash")
        if status != "proved":
            fail("proved proofState requires proved status")
    elif proof == "conditional":
        if not cond:
            fail("conditional with empty conditionalOn")
        if status != "conditional":
            fail("conditional proofState requires conditional status")
    elif proof == "skeleton":
        if status not in {"openMath", "infraOnly"}:
            fail("skeleton may only emit openMath/infraOnly")
    else:
        fail(f"unknown proofState {proof!r}")

def emit(egc_json_path: str, out_path: str) -> None:
    root = pathlib.Path(".")
    egc = json.loads(pathlib.Path(egc_json_path).read_text())
    validate(egc)
    files = sorted(
        p for p in root.rglob("*")
        if p.is_file() and ".lake" not in p.parts and ".git" not in p.parts
    )
    egc["artifacts"] = {str(p): sha256_file(p) for p in files}
    pathlib.Path(out_path).write_text(json.dumps(egc, indent=2, sort_keys=True) + "\n")
    print("EGC_EMIT_GREEN")

if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: emit_certificate.py INPUT.json OUTPUT.json")
    emit(sys.argv[1], sys.argv[2])
