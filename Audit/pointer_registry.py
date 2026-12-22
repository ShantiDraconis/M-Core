#!/usr/bin/env python3
"""Audit or populate source pointers in tracked JSON records. No proof promotion."""
import argparse
import json
import subprocess
from pathlib import Path

ROOT = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
def git(*args):
    return subprocess.check_output(["git",*args],cwd=ROOT)
def recover(src, ident):
    commit = src.get("commit_sha", src.get("commit"))
    blob = src.get("blob_sha", src.get("blob"))
    path = src.get("arquivo_origem",src.get("arquivo"))
    line = src.get("linha")
    repo = src.get("repo_origem",src.get("repo"))
    branch = src.get("branch_origem",src.get("branch"))
    if repo not in ("ShantiDraconis/M-Core","M-Core"):
        return {"id":ident,"resultado":"TO_RECOVER","procurou_em":[src]}
    try:
        if not all(isinstance(v,str) and v for v in (commit,blob,path,branch)) or type(line) is not int:
            raise ValueError("incomplete locator")
        if git("rev-parse",commit+":"+path).decode().strip()!=blob:
            raise ValueError("blob mismatch")
        lines=git("show",commit+":"+path).decode("utf-8").splitlines()
        end=src.get("linha_final",line)
        if not 1<=line<=end<=len(lines):
            raise ValueError("line mismatch")
        return {"id":ident,"repo":repo,"branch":branch,"commit":commit,"blob":blob,"arquivo":path,"linha":line,"linha_final":end,"trecho_exato":"\n".join(lines[line-1:end])}
    except (ValueError,TypeError,subprocess.CalledProcessError):
        return {"id":ident,"resultado":"TO_RECOVER","procurou_em":[{"source":src,"command":["git","show",str(commit)+":"+str(path)]}]}
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--apply",action="store_true")
    p.add_argument("--scope",default="FINAL_ROOT/")
    args=p.parse_args()
    changes=[]
    scanned=0
    unresolved=0
    for raw in git("ls-files","-z").split(b"\0"):
        name=raw.decode("utf-8")
        if not name.startswith(args.scope) or not name.endswith(".json"):
            continue
        path=ROOT/name
        obj=json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(obj,dict):
            continue
        scanned+=1
        ident=obj.get("identidade",{}).get("id") or obj.get("meta",{}).get("id") or path.stem
        sources=obj.get("fontes",[])
        if not isinstance(sources,list):
            sources=[]
        if isinstance(obj.get("ponteiro"),dict):
            sources=[*sources,obj["ponteiro"]]
        pointers=[recover(s,ident) for s in sources if isinstance(s,dict)]
        if not pointers:
            pointers=[{"id":ident,"resultado":"TO_RECOVER","procurou_em":[{"arquivo":name,"campo":"fontes / ponteiro"}]}]
        unresolved+=sum(x.get("resultado")=="TO_RECOVER" for x in pointers)
        if obj.get("source_pointers")==pointers:
            continue
        obj["source_pointers"]=pointers
        changes.append((path,obj))
    if args.apply:
        for path,obj in changes:
            temp=path.with_suffix(".json.pointer-tmp")
            temp.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
            temp.replace(path)
    print(json.dumps({"scanned":scanned,"changed":len(changes),"unresolved_pointers":unresolved,"applied":args.apply,"kernel_executed":False}))
if __name__=="__main__":
    main()
