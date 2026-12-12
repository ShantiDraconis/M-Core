#!/usr/bin/env python3
"""Check a Lean audit log against a list of expected theorems.

usage: check_gate.py AUDIT_LOG EXPECTED_LIST

Exit 0 only if every expected theorem has a `#print axioms` line in the log, every such line lists
only propext, Classical.choice and Quot.sound, and the log contains no Lean error. Anything else,
including sorryAx or a missing theorem, exits 1.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(log_path, expected_path):
    text = open(log_path, encoding="utf-8", errors="replace").read()
    expected = [l.strip() for l in open(expected_path) if l.strip() and not l.startswith("#")]
    if not expected:
        print("EMPTY_EXPECTED_LIST\nCHECK_GATE=FAIL")
        return 1
    axioms = {}
    for m in re.finditer(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", text, re.S):
        names = frozenset(a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip())
        axioms.setdefault(m.group(1), set()).add(names)
    for m in re.finditer(r"'(\S+?)' does not depend on any axioms", text):
        axioms.setdefault(m.group(1), set()).add(frozenset())
    errors = [l for l in text.splitlines() if re.search(r"(^|:\s*)error\b", l)]
    ok = True
    for name in expected:
        if name not in axioms:
            print(f"MISSING   {name}")
            ok = False
            continue
        if len(axioms[name]) != 1:
            print(f"CONFLICT  {name}")
            ok = False
            continue
        reported = sorted(next(iter(axioms[name])))
        bad = [a for a in reported if a not in ALLOWED]
        status = "CERTIFIED" if not bad else "REJECTED"
        ok = ok and not bad
        print(f"{status:9} {name}  axioms={reported}" + (f"  forbidden={bad}" if bad else ""))
    if errors:
        ok = False
        print(f"ERRORS    {len(errors)}")
        for l in errors[:20]:
            print("  " + l)
    print("CHECK_GATE=" + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))
