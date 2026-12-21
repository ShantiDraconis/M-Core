#!/usr/bin/env python3
"""Independent exact-terminal audit. No historical obligation/status is a proof.
Only build submitted direct gates; never synthesize a conjecture or a placeholder.
A separate kernel invocation checks the fully qualified target and transitive axioms.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORDER = ["RH", "Beal", "NS", "PNP", "Hodge", "BSD", "YM"]
# Pin propositions in code as well as config. Binding the two pending targets
# requires a reviewed code change, not a status flag or arbitrary user model.
CANONICAL = {
    "RH": ("Mathlib", "_root_.RiemannHypothesis"),
    "Beal": ("ATK.Conditional.Beal", "_root_.ATK.Conditional.Beal.BealConjecture"),
    "NS": ("ATK.ClosedMathReal", "_root_.ATK.ClosedMathReal.NSReal"),
    "PNP": ("ATK.LigacaoPNP", "_root_.ATK.LigacaoPNP.PneNP"),
    "Hodge": (None, None),
    "BSD": ("ATK.BSDRefinada", "_root_.ATK.BSDRefinada.ClayBSDCompleto"),
    "YM": (None, None),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(str(path)+".tmp", "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.flush()
        os.fsync(f.fileno())
    os.replace(str(path)+".tmp", path)


def run(root, cmd, timeout):
    try:
        p = subprocess.run(cmd, cwd=root, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except (OSError, subprocess.TimeoutExpired) as exc:
        return 1, str(exc)


def audit_axioms(log, theorem):
    pat = r"'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]"
    matches = re.findall(pat, log, re.S)
    zero = re.findall(r"'" + re.escape(theorem) + r"' does not depend on any axioms", log)
    if len(matches) + len(zero) != 1:
        return None
    return sorted({a.strip() for a in matches[0].split(",") if a.strip()}) if matches else []


def verify_wrapper(root, code, theorem, timeout, runner):
    fd, name = tempfile.mkstemp(suffix=".lean", prefix="DirectCheck_", dir=root)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(code)
        rc, log = runner(root, ["lake", "env", "lean", name], timeout)
        ax = audit_axioms(log, theorem)
        ok = rc == 0 and ax is not None and set(ax) <= ALLOWED and "declaration uses 'sorry'" not in log
        return {"ok": ok, "axioms": ax, "reason": "" if ok else "KERNEL_REJECTED_OR_UNAUDITED",
                "log_tail": log[-3500:]}
    finally:
        os.unlink(name)


def check_gate(root, line, negative, ready, timeout, runner):
    suffix = line["id"] + ("Refutacao" if negative else "")
    module = "ATK.Terminal.Direct." + suffix
    theorem = module + (".refutacao" if negative else ".terminal")
    path = root / (module.replace(".", "/") + ".lean")
    gate = {"source": str(path.relative_to(root)), "module": module, "theorem": theorem, "ok": False}
    if line["fidelity"] != "FIXED" or not line["statement"] or not line["import"]:
        return dict(gate, reason="CANONICAL_TARGET_UNBOUND")
    if not path.is_file():
        return dict(gate, reason="TERMINAL_PROOF_ABSENT")
    if not ready:
        return dict(gate, reason="KERNEL_UNAVAILABLE")
    source = path.read_bytes()
    gate["source_sha256"] = digest(source)
    # Reject placeholder declarations and trusted-code escape hatches in submissions.
    code_only = re.sub(r"/-.*?-/", "", source.decode("utf-8"), flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern)\b", code_only):
        return dict(gate, reason="FORBIDDEN_SOURCE")
    rc, log = runner(root, ["lake", "build", module], timeout)
    if rc:
        return dict(gate, reason="BUILD_FAILED", log_tail=log[-3500:])
    stmt = line["statement"]
    target = "¬ (" + stmt + ")" if negative else stmt
    code = f"import {line['import']}\nimport {module}\n\nexample : {target} := _root_.{theorem}\n#print axioms {theorem}\n"
    checked = verify_wrapper(root, code, theorem, timeout, runner)
    if not path.is_file() or path.read_bytes() != source:
        return dict(gate, reason="SOURCE_CHANGED_DURING_AUDIT")
    return dict(gate, **checked)


def classify(proved, refuted):
    return "INCONSISTENTE" if proved and refuted else "PROVADA" if proved else "REFUTADA" if refuted else "ABERTA"


def compute(root, config, ready, timeout=180, runner=run):
    lines = config["lines"]
    if [l["id"] for l in lines] != ORDER:
        raise ValueError("exactly seven canonical lines in fixed order required")
    for line in lines:
        expected = CANONICAL[line["id"]]
        if (line["import"], line["statement"]) != expected or line["fidelity"] != ("FIXED" if expected[0] else "UNBOUND"):
            raise ValueError("canonical statement mismatch: " + line["id"])
    results = []
    for line in lines:
        p = check_gate(root, line, False, ready, timeout, runner)
        r = check_gate(root, line, True, ready, timeout, runner)
        results.append({"id": line["id"], "statement": line["statement"], "fidelity": line["fidelity"],
                        "estado": classify(p["ok"], r["ok"]), "proof": p, "refutation": r})
    g = sum(l["estado"] == "PROVADA" for l in results)
    f = sum(l["estado"] == "REFUTADA" for l in results)
    inconsistent = sum(l["estado"] == "INCONSISTENTE" for l in results)
    root_check = None
    witness = None
    final_root = None
    payload = None
    if g == 7:
        imports = sorted({l["import"] for l in lines} | {r["proof"]["module"] for r in results})
        target = " ∧ ".join("(" + l["statement"] + ")" for l in lines)
        terms = ", ".join("_root_." + r["proof"]["theorem"] for r in results)
        witness = "\n".join("import " + m for m in imports) + f"\n\ntheorem mcoreDirectRootWitness : {target} := ⟨{terms}⟩\n#print axioms mcoreDirectRootWitness\n"
        root_check = verify_wrapper(root, witness, "mcoreDirectRootWitness", timeout, runner)
        if root_check["ok"]:
            payload = {"spec": digest(json.dumps(config, sort_keys=True).encode()),
                       "witness": digest(witness.encode()),
                       "commit": os.environ.get("RAILWAY_GIT_COMMIT_SHA"),
                       "toolchain": digest((root / "lean-toolchain").read_bytes()) if (root / "lean-toolchain").is_file() else None,
                       "lake_manifest": digest((root / "lake-manifest.json").read_bytes()) if (root / "lake-manifest.json").is_file() else None,
                       "proofs": [(r["id"], r["proof"]["source_sha256"], r["proof"]["axioms"]) for r in results]}
            final_root = digest(json.dumps(payload, sort_keys=True).encode())
        else:
            witness = None
    return {
        "schema": config["schema"], "route": "DIRECT", "lines": results,
        "summary": {"LINES_GREEN": f"{g}/7", "RESOLVED": f"{g+f}/7", "REFUTED": f,
                    "INCONSISTENT": inconsistent, "CLOSED_MATH": final_root is not None,
                    "OPEN_MATH": final_root is None, "FINAL_ROOT": final_root,
                    "certificate_issued": final_root is not None},
        "root_check": root_check, "root_witness_lean": witness, "certificate_payload": payload,
        "kernel_ready": ready
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True, type=Path)
    ap.add_argument("--output", required=True, type=Path)
    ap.add_argument("--kernel-unavailable", action="store_true")
    ap.add_argument("--timeout", type=int, default=180)
    a = ap.parse_args()
    root = a.root.resolve()
    config = json.loads((root / "scripts/direct_terminal_gates.json").read_text())
    result = compute(root, config, not a.kernel_unavailable, max(1, a.timeout))
    result["checked_at"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    atomic_json(a.output, result)
    print("SHANTI_DIRECT_TERMINAL " + json.dumps(result["summary"], ensure_ascii=False))


if __name__ == "__main__":
    main()
