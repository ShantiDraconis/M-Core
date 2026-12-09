#!/usr/bin/env python3
"""Opt-in bounded Lake build orchestration; never issues M-Core certificates."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PHASES = {"Lib": 1500, "New": 1050, "Main": 150}
NAMES = ("riemannHypothesis", "riemannZeta_eq_zero_re",
         "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re",
         "LFunction_eq_zero_re_of_isPrimitive")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
PIN_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def probe():
    def read(path):
        try:
            return Path(path).read_text().strip()
        except OSError:
            return None
    return {"affinity_cpus": len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count(),
            "cpu_max": read("/sys/fs/cgroup/cpu.max"),
            "memory_max": read("/sys/fs/cgroup/memory.max"),
            "memory_current": read("/sys/fs/cgroup/memory.current"),
            "pids_max": read("/sys/fs/cgroup/pids.max"),
            "free_disk_bytes": shutil.disk_usage(Path.cwd()).free,
            "lean_num_threads": os.environ.get("LEAN_NUM_THREADS")}


def fingerprint(root):
    h = hashlib.sha256()
    files = sorted([root / p for p in PIN_FILES] + list((root / "src").rglob("*.lean")) + ([root / "GRHAudit.lean"] if (root / "GRHAudit.lean").exists() else []))
    require(len(files) > len(PIN_FILES), "No Lean sources found")
    for p in files:
        h.update(str(p.relative_to(root)).encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def inventory(root):
    return {k: len(list((root / "src" / k).rglob("*.lean"))) for k in ("Lib", "New")}


def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def bounded(cmd, root, seconds, log=None):
    # GNU timeout kills the process group, including Lean children.
    with open(log, "w") if log else open(os.devnull, "w") as out:
        if log:
            result = subprocess.run(["timeout", "-k", "15", str(seconds), *cmd], cwd=root, stdout=out, stderr=subprocess.STDOUT)
        else:
            result = subprocess.run(["timeout", "-k", "15", str(seconds), *cmd], cwd=root)
    if log:
        print(Path(log).read_text(), end="", flush=True)
    require(result.returncode == 0, f"{cmd}: exit {result.returncode}")


def axioms(text):
    require(not re.search(r"\bsorryAx\b|declaration uses 'sorry'", text), "sorry in audit")
    result = {}
    for name in NAMES:
        pat = r"^'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$"
        matches = re.findall(pat, text, re.M)
        require(len(matches) == 1, f"Missing/ambiguous axiom report: {name}")
        items = {a.strip() for a in matches[0].split(",") if a.strip()}
        require(items <= ALLOW, f"Unexpected axioms for {name}: {items - ALLOW}")
        result[name] = sorted(items)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["plan", "phase", "audit", "probe"])
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path("/tmp/mcore-incremental"))
    parser.add_argument("--phase", choices=PHASES)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    root, state = args.root.resolve(), args.state.resolve()
    if args.action == "probe":
        print(json.dumps(probe(), indent=2)); return
    digest = fingerprint(root)
    plan = {"source_sha256": digest, "inventory": inventory(root), "phases_seconds": PHASES,
            "scheduler": "Lake native dependency graph and traces", "resources": probe(), "terminal_certificate": False}
    if args.action == "plan":
        print(json.dumps(plan, indent=2)); return
    require(args.execute, "Explicit --execute required")
    require(inventory(root) == {"Lib": 573, "New": 219}, "Unexpected GRH source inventory")
    require((root / "src/Statements.lean").is_file() and (root / "src/Main.lean").is_file(), "Missing terminal sources")
    state.mkdir(parents=True, exist_ok=True)
    if args.action == "phase":
        require(args.phase is not None, "--phase required")
        checkpoint = state / (args.phase + ".json")
        checkpoint.unlink(missing_ok=True)
        (state / "result.json").unlink(missing_ok=True)
        started = time.monotonic()
        # Lake itself validates cached traces and import dependencies; never skip based on a marker.
        bounded(["lake", "build", "--fail-fast", args.phase], root, PHASES[args.phase])
        require(fingerprint(root) == digest, "Source/pin mutation during build")
        atomic_json(checkpoint, {"phase": args.phase, "source_sha256": digest, "seconds": round(time.monotonic()-started, 3), "status": "BUILD_PASS", "terminal_certificate": False})
    else:
        result = state / "result.json"
        result.unlink(missing_ok=True)
        for phase in PHASES:
            data = json.loads((state / (phase + ".json")).read_text())
            require(isinstance(data, dict) and all(data.get(k) == v for k, v in {"phase": phase, "source_sha256": digest, "status": "BUILD_PASS", "terminal_certificate": False}.items()), "Invalid checkpoint")
        log = state / "axioms.log"
        bounded(["lake", "env", "lean", "GRHAudit.lean"], root, 120, log)
        report = axioms(log.read_text())
        require(fingerprint(root) == digest, "Source/pin mutation during audit")
        atomic_json(result, {"status": "GRH_EXTERNAL_BUILD_AND_AXIOMS_PASS", "source_sha256": digest, "axioms": report, "mcore_terminal_certificate": False})
        print("GRH_EXTERNAL_BUILD_AND_AXIOMS_PASS; NO_MCORE_TERMINAL_CERTIFICATE")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError) as exc:
        print(f"FAIL_CLOSED: {exc}", file=sys.stderr)
        sys.exit(1)
