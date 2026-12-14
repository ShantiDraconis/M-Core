import json,pathlib,subprocess,shutil
root=pathlib.Path(__file__).resolve().parent.parent
state=root/"universal"/"state"
state.mkdir(exist_ok=True)
results=[]
for p in sorted(root.rglob("*.tex")):
    if any(x in {".git",".lake",".venv","state"} for x in p.parts) or p.is_symlink(): continue
    if "\\documentclass" not in p.read_text(errors="replace"): continue
    target=state/"publications"/p.relative_to(root).with_suffix("")
    target.mkdir(parents=True,exist_ok=True)
    if not shutil.which("latexmk"):
        results.append({"path":str(p.relative_to(root)),"status":"TOOL_MISSING"})
        continue
    try:
        q=subprocess.run(["latexmk","-pdf","-no-shell-escape","-interaction=nonstopmode","-halt-on-error","-outdir="+str(target),p.name],cwd=p.parent,capture_output=True,text=True,timeout=300)
        (target/"build.log").write_text(q.stdout+q.stderr)
        results.append({"path":str(p.relative_to(root)),"status":"PASS" if q.returncode==0 and (target/(p.stem+".pdf")).exists() else "FAIL","exit_code":q.returncode})
    except subprocess.TimeoutExpired:
        results.append({"path":str(p.relative_to(root)),"status":"TIMEOUT"})
(state/"publication-build.json").write_text(json.dumps(results,indent=2))
raise SystemExit(0 if results and all(x["status"]=="PASS" for x in results) else 2)
