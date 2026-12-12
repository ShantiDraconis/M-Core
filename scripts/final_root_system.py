#!/usr/bin/env python3
"""Verify FINAL_ROOT for M-Core's operational release, never for mathematical claims."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KERNEL = ROOT / "atk-kernel"


def run(*args, cwd=ROOT, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180, check=False)
    if p.returncode:
        raise RuntimeError(f"{args[0]} exited {p.returncode}: {p.stdout[-1500:]}")
    return p.stdout.strip()


def lean_core(source, tmp):
    required = (KERNEL / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = run("lean", "--version", cwd=KERNEL)
    if re.search(r"\bversion " + re.escape(required) + r"[,\s]", version) is None:
        raise RuntimeError(f"Expected Lean {required}; found {version}")
    fixture = tmp / "Valid.lean"
    fixture.write_text("theorem final_root_core_smoke : (1 : Nat) = 1 := rfl\n#print axioms final_root_core_smoke\n")
    expected = tmp / "expected.txt"
    expected.write_text("final_root_core_smoke\n")
    audit = tmp / "audit.log"
    audit.write_text(run("lean", str(fixture), cwd=KERNEL) + "\n")
    run(sys.executable, "gate/check_gate.py", str(audit), str(expected), cwd=KERNEL)
    log = run("bash", "atk-kernel/gate/run_targets.sh",
              env={**os.environ, "TARGET_SHA": source, "GATE_MODE": "selftest"})
    if not {"SELFTEST=PASS", "KERNEL_GATE_EXIT=0"}.issubset(log.splitlines()):
        raise RuntimeError("Lean negative controls did not complete")
    return version


def main():
    checks = {}

    def check(name, action):
        try:
            evidence = action()
        except (RuntimeError, OSError, subprocess.SubprocessError) as e:
            checks[name] = {"status": "FAIL", "detail": str(e)}
        else:
            checks[name] = {"status": "PASS", "detail": evidence}

    source = None
    try:
        source = run("git", "rev-parse", "HEAD")
        if not re.fullmatch("[0-9a-f]{40}", source):
            raise RuntimeError("Invalid source commit")
        if run("git", "status", "--porcelain", "--untracked-files=no"):
            raise RuntimeError("Tracked files differ from the source commit")
        checks["source"] = {"status": "PASS", "detail": source}
    except (RuntimeError, OSError, subprocess.SubprocessError) as e:
        checks["source"] = {"status": "FAIL", "detail": str(e)}
    if checks["source"]["status"] == "PASS":
        check("dependency_pins", lambda: run("sha256sum", "-c", "gate/PIN.sha256", cwd=KERNEL))
        check("index", lambda: run(sys.executable, "scripts/tests/test_final_root_lookup_markdown.py", str(ROOT)))
        check("axiom_parser", lambda: run(sys.executable, "atk-kernel/gate/test_check_gate_independent.py"))
        check("gate_control_flow_simulated", lambda: run("bash", "atk-kernel/gate/test/mock_test.sh").splitlines()[-1].split("  fixtures:")[0])
        if shutil.which("lean") is None:
            checks["lean_core"] = {"status": "PENDING", "detail": "Install the repository's pinned Lean toolchain"}
        elif checks["dependency_pins"]["status"] == "PASS":
            with tempfile.TemporaryDirectory(prefix="mcore-root-") as d:
                check("lean_core", lambda: lean_core(source, Path(d)))
        def unchanged():
            if run("git", "rev-parse", "HEAD") != source or run("git", "status", "--porcelain", "--untracked-files=no"):
                raise RuntimeError("Source changed during verification")
            return source
        check("source_unchanged", unchanged)
    expected = {"source", "dependency_pins", "index", "axiom_parser",
                "gate_control_flow_simulated", "lean_core", "source_unchanged"}
    failed = any(c["status"] == "FAIL" for c in checks.values())
    passed = expected == checks.keys() and all(c["status"] == "PASS" for c in checks.values())
    report = {
        "FINAL_ROOT": "VERIFIED" if passed else ("FAILED" if failed else "PENDING"),
        "scope": "mcore.system.v1",
        "source_commit": source,
        "mathematical_claims_certified": [],
        "checks": checks,
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0 if passed else (1 if failed else 2)


if __name__ == "__main__":
    sys.exit(main())
