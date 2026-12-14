import json, pathlib, subprocess, re
root=pathlib.Path(__file__).resolve().parent
index=json.loads((root/"UNIVERSAL_MASTER_INDEX.json").read_text())
state=root/"state"
state.mkdir(exist_ok=True)
results=[]
allowed={"propext","Classical.choice","Quot.sound"}
for module, record in index["formal_modules"].items():
    for name in record.get("theorems",[]):
        qualified=name if "." in name else module+"."+name
        source=state/"AuditDeclaration.lean"
        source.write_text(f"import {module}\n#print axioms {qualified}\n")
        try:
            p=subprocess.run(["lake","env","lean",str(source)],cwd=root,capture_output=True,text=True,timeout=180)
            output=p.stdout+p.stderr
            match=re.search(r"depends on axioms: \[([^\]]*)\]",output)
            axioms=[a.strip() for a in match.group(1).split(",") if a.strip()] if match else []
            recognized=bool(match) or "does not depend on any axioms" in output
            status="PASS" if p.returncode==0 and recognized and set(axioms)<=allowed else "REVIEW_REQUIRED"
            results.append(dict(module=module,declaration=qualified,status=status,axioms=axioms,output=output,exit_code=p.returncode))
        except (OSError,subprocess.TimeoutExpired) as e:
            results.append(dict(module=module,declaration=qualified,status="NOT_VERIFIED",error=str(e)))
        (state/"axiom-audit.json").write_text(json.dumps(results,indent=2))
raise SystemExit(0 if results and all(r["status"]=="PASS" for r in results) else 2)
