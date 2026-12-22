#!/usr/bin/env python3
"""Validate certificate JSON files and enforce basic epistemic firewalls."""
from __future__ import annotations
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
CERTS = ROOT / "certificates"
SHA40 = re.compile(r"^[0-9a-f]{40}$")
STATUSES = {"PROVED_FORMAL","PROVED_EXTERNAL","NUMERICAL_EVIDENCE","CONJECTURE","OPEN_BRIDGE","REFUTED","UNKNOWN"}


def validate(doc: dict, path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    required = {"certificate_id","subject","status","source","statement","dependencies","checks","created_at"}
    missing = sorted(required - doc.keys())
    if missing:
        errors.append(f"missing fields: {', '.join(missing)}")
        return errors
    if doc["status"] not in STATUSES:
        errors.append("invalid status")
    source = doc.get("source", {})
    if not SHA40.fullmatch(str(source.get("commit_sha", ""))):
        errors.append("source.commit_sha must be an immutable 40-hex SHA")
    checks = doc.get("checks", {})
    if doc["status"] == "PROVED_FORMAL":
        if checks.get("build") != "PASS": errors.append("PROVED_FORMAL requires build=PASS")
        if checks.get("tests") != "PASS": errors.append("PROVED_FORMAL requires tests=PASS")
        if checks.get("axiom_audit") != "PASS": errors.append("PROVED_FORMAL requires axiom_audit=PASS")
    if doc["status"] == "NUMERICAL_EVIDENCE" and not doc.get("evidence"):
        errors.append("NUMERICAL_EVIDENCE requires evidence")
    return errors


def main() -> int:
    CERTS.mkdir(exist_ok=True)
    files = sorted(CERTS.glob("**/*.json"))
    failures = 0
    for path in files:
        try:
            doc = json.loads(path.read_text())
            errors = validate(doc, path)
        except Exception as exc:
            errors = [f"parse error: {exc}"]
        if errors:
            failures += 1
            print(f"RED {path.relative_to(ROOT)}")
            for err in errors: print(f"  - {err}")
        else:
            print(f"GREEN {path.relative_to(ROOT)}")
    print(f"validated={len(files)} failures={failures}")
    return 1 if failures else 0

if __name__ == "__main__":
    sys.exit(main())
