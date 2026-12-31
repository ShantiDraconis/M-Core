#!/usr/bin/env python3
"""Fail-closed LEGI source audit and optional native build."""
import argparse, hashlib, json, pathlib, re, shutil, subprocess, sys
ROOT=pathlib.Path(__file__).resolve().parents[2]
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--build",action="store_true")
    p.add_argument("--report",type=pathlib.Path)
    a=p.parse_args()
    manifest=json.loads((ROOT/"research/LEGI_LIER/CERTIFICATE_QC.json").read_text())
    kernel=ROOT/"atk-kernel"
    modules=manifest["modules"]
    errors=[]; hashes={}; graph={}
    if len(modules)!=len(set(modules)): errors.append("duplicate modules")
    for m in modules:
        path=kernel/"ATK"/"LEGI"/(m+".lean")
        if not path.is_file(): errors.append("missing "+m);continue
        raw=path.read_bytes(); hashes[m]=hashlib.sha256(raw).hexdigest()
        graph[m]=re.findall(r"^import ATK\.LEGI\.(\w+)\s*$",raw.decode(),re.M)
    visited=set(); active=set()
    def visit(m):
        if m in active: errors.append("cycle "+m);return
        if m in visited:return
        if m not in graph:errors.append("unregistered import "+m);return
        active.add(m)
        for d in graph[m]:visit(d)
        active.remove(m);visited.add(m)
    root=(kernel/"ATKLEGI.lean").read_text()
    for m in re.findall(r"^import ATK\.LEGI\.(\w+)\s*$",root,re.M):visit(m)
    if set(modules)!=visited:errors.append("unreachable modules "+str(sorted(set(modules)-visited)))
    report={"source_errors":errors,"sha256":hashes,"native_build":"not_requested","leanchecker":"not_executed","terminal_certification":"not_established"}
    if a.build and not errors:
        if not shutil.which("lake"):report["native_build"]="blocked_missing_lake"
        else:
            r=subprocess.run(["lake","build","ATKLEGI"],cwd=kernel)
            report["native_build"]="passed" if r.returncode==0 else "failed"
    print(json.dumps(report,indent=2))
    if a.report:a.report.write_text(json.dumps(report,indent=2)+"\n")
    return int(bool(errors) or (a.build and report["native_build"]!="passed"))
if __name__=="__main__":sys.exit(main())
