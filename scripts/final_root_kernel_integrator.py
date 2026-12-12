"""Run Lean diagnostics in a trusted checkout; never certify conjectures."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")

def run(root, module, theorem, timeout):
    if not NAME.fullmatch(module) or not NAME.fullmatch(theorem):
        raise ValueError("Invalid Lean identifier")
    def command(args):
        try:
            p = subprocess.run(args,cwd=root,capture_output=True,text=True,timeout=timeout)
            return {"exit_code":p.returncode,"stdout":p.stdout,"stderr":p.stderr}
        except (OSError,subprocess.TimeoutExpired) as e:
            return {"exit_code":None,"error":str(e)}
    revision=command(["git","rev-parse","HEAD"])
    dirty=command(["git","status","--porcelain"])
    version=command(["lake","env","lean","--version"])
    build=command(["lake","build","+"+module])
    diagnostic=None
    source=f"import {module}\n#print axioms {theorem}\n#check {theorem}\n"
    if build["exit_code"]==0:
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/"Audit.lean"
            path.write_text(source)
            diagnostic=command(["lake","env","lean",str(path)])
    return {"module":module,"theorem":theorem,"revision":revision,"working_tree":dirty,
            "lean_version":version,"build":build,"diagnostic":diagnostic,
            "audit_source_sha256":hashlib.sha256(source.encode()).hexdigest(),
            "official_statement_equivalence":"NOT_VERIFIED",
            "axiom_policy_status":"REVIEW_REQUIRED","FINAL_ROOT":None,
            "promotion_authorized":False}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--root",type=Path,default=Path("."))
    p.add_argument("--module",required=True)
    p.add_argument("--theorem",required=True)
    p.add_argument("--timeout",type=int,default=7200)
    a=p.parse_args()
    if not 1<=a.timeout<=7200:
        p.error("timeout must be between 1 and 7200 seconds")
    print(json.dumps(run(a.root.resolve(),a.module,a.theorem,a.timeout),indent=2))

if __name__=="__main__":
    main()
