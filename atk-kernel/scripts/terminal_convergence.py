import hashlib, json, pathlib, subprocess
root = pathlib.Path(__file__).resolve().parents[1]
out = root / "audit-build/terminal-search"
out.mkdir(parents=True, exist_ok=True)
cfg = json.loads((root / "scripts/terminal_search.json").read_text())
run = subprocess.run(["python3", "scripts/terminal_search.py"], cwd=root)
results = out / "results.json"
rows = json.loads(results.read_text()) if run.returncode == 0 and results.exists() else []
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
conclusions = []
for t in cfg["targets"]:
    evidence = []
    for r in rows:
        if r["target"] != t["id"]:
            continue
        source = root / r["source"]
        log = source.with_suffix(".log")
        evidence.append({**r, "source_sha256": digest(source), "log_sha256": digest(log)})
    sides = sorted({r["polarity"] for r in evidence if r["status"] == "CANDIDATE_COMPILED"})
    state = "CONFLICT_REQUIRES_AUDIT" if len(sides) == 2 else "CANDIDATE_REQUIRES_AUDIT" if sides else "OPEN"
    conclusions.append({"id": t["id"], "statement": t["expression"], "binders": t["binders"],
                        "state": state, "candidate_polarities": sides, "evidence": evidence,
                        "terminal_witness": "UNDETERMINED"})
report = {"commit": subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip(),
          "config_sha256": digest(root / "scripts/terminal_search.json"),
          "search_exit": run.returncode, "statement_status": cfg["statement_status"],
          "problems": conclusions, "certified_terminal_count": 0,
          "FINAL_ROOT_CLASSICAL": "OPEN",
          "reason": "Candidate compilation does not establish statement fidelity or terminal certification."}
(out / "FINAL_ROOT_SEARCH_REPORT.json").write_text(json.dumps(report,indent=2))
print(json.dumps(report,indent=2))
raise SystemExit(run.returncode or 1)
