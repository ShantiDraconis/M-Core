import json, pathlib, subprocess, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[1]
cfg = json.loads((ROOT / "scripts/terminal_search.json").read_text())
out = ROOT / "audit-build/terminal-search"
out.mkdir(parents=True, exist_ok=True)
rows = []
subprocess.run(["lake", "build", "+ATK.TerminalObligationAudit"], cwd=ROOT, check=True)
for target in cfg["targets"]:
    for polarity in cfg["polarities"]:
        prop = "(" + target["expression"] + ")"
        if polarity == "negative":
            prop = "¬ " + prop
        for i, tactic in enumerate(cfg["attempts"]):
            name = "candidate_" + target["id"] + "_" + polarity + "_" + str(i)
            source = ("import ATK.TerminalObligationAudit\n"
                      + "set_option maxHeartbeats " + str(cfg["max_heartbeats"]) + "\n"
                      + "theorem " + name + " " + target["binders"] + " : " + prop
                      + " := by\n  " + tactic + "\n#print axioms " + name + "\n")
            path = out / (name + ".lean")
            path.write_text(source)
            try:
                p = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                   capture_output=True, text=True, timeout=cfg["timeout_seconds"])
                log = p.stdout + p.stderr
                status = "CANDIDATE_COMPILED" if p.returncode == 0 and "sorryAx" not in log else "OPEN"
            except subprocess.TimeoutExpired:
                log, status = "TIMEOUT", "OPEN"
            (out / (name + ".log")).write_text(log)
            rows.append(dict(target=target["id"], polarity=polarity, tactic=tactic,
                             status=status, promotion="NOT_PROMOTED", source=str(path.relative_to(ROOT))))
            (out / "results.json").write_text(json.dumps(rows, indent=2))
            if status == "CANDIDATE_COMPILED":
                break
print(json.dumps(rows, indent=2))
