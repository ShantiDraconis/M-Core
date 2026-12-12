#!/usr/bin/env python3
"""Independent log-fixture regression test. Does not invoke Lean."""
import pathlib
import subprocess
import sys
import tempfile

gate = pathlib.Path(__file__).with_name("check_gate.py")
names = gate.with_name("expected_minimal.txt").read_text().splitlines()
expected_list = "\n".join(names) + "\n"
good = f"'{names[0]}' depends on axioms: [propext]\n"
bad = f"'{names[0]}' depends on axioms: [sorryAx]\n"
others = "".join(f"'{n}' does not depend on any axioms\n" for n in names[1:])
clean = good + others
cases = {
    "clean": (clean, expected_list, 0),
    "missing": (others, expected_list, 1),
    "forbidden": (bad + others, expected_list, 1),
    "Lean_error": (clean + "A.lean:1:1: error: bad type\n", expected_list, 1),
    "conflict_bad_first": (bad + clean, expected_list, 1),
    "conflict_bad_last": (clean + bad, expected_list, 1),
    "empty_expected": (clean, "", 1),
    "consistent_duplicate": (clean + good, expected_list, 0),
    "conflict_axiom_free": (
        clean + f"'{names[0]}' does not depend on any axioms\n", expected_list, 1
    ),
}
with tempfile.TemporaryDirectory() as tmp:
    d = pathlib.Path(tmp)
    log = d / "audit.log"
    expected = d / "expected"
    failed = 0
    for name, (log_text, expected_text, code) in cases.items():
        log.write_text(log_text)
        expected.write_text(expected_text)
        result = subprocess.run(
            [sys.executable, str(gate), str(log), str(expected)],
            capture_output=True, text=True, check=False,
        )
        failed += result.returncode != code
        print(f"{name}: expected {code}, got {result.returncode}")
    print(f"{len(cases) - failed}/{len(cases)} passed")
sys.exit(1 if failed else 0)
