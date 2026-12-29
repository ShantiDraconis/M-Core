"""Pinned, kernel-validated DAG synthesis for independently proved fragments.

Nodes describe exact Lean types, an acyclic list of prerequisites, proof/refutation
candidates, and optionally the exact original consumer to replay. This is a
bounded synthesis driver (not a general decision procedure for open mathematics).
It never changes the hypothesis ledger. Only trusted locally authored snippets
are accepted; it is not a process sandbox.
"""
from __future__ import annotations
import argparse, hashlib, json, os, pathlib, re, subprocess, time
from research_engine import STANDARD, MOD, safe, git_blob, sha, write_json

NODE = re.compile(r"^[A-Za-z][A-Za-z0-9_]{0,70}$")
PLACEHOLDER = re.compile(r"\{\{([A-Za-z][A-Za-z0-9_]{0,70})\}\}")
HASHES = {}

def digest(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()

def fast_sha(p):
    """Memoize only identical file identities within this process (including ctime).
    Fresh process always reads actual bytes; ctime catches content edits even with
    restored mtime. This is an optimization, not an authorization boundary.
    """
    p=pathlib.Path(p); s=p.stat()
    key=(str(p.resolve()),s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    if key not in HASHES: HASHES[key]=sha(p)
    return HASHES[key]

def environment_pin(lean, search_paths):
    lean=pathlib.Path(lean).resolve()
    version=subprocess.run([str(lean),"--version"],check=True,capture_output=True,text=True).stdout.strip()
    core=pathlib.Path(subprocess.run([str(lean),"--print-prefix"],check=True,capture_output=True,text=True).stdout.strip())/"lib/lean"
    roots=[pathlib.Path(x).resolve() for x in search_paths]+[core.resolve()]
    records=[]
    # Conservative full import search-root pin: changing ANY compiled artifact,
    # not only a direct import, invalidates cached proof attempts.
    for i,root in enumerate(roots):
        if not root.is_dir(): raise ValueError("missing artifact search root: "+str(root))
        for p in sorted(root.rglob("*")):
            if not p.is_file(): continue
            n=p.name
            if ".olean" in n or n.endswith((".so",".dylib",".dll")):
                records.append([i,str(p.relative_to(root)),fast_sha(p)])
    body={"lean_version":version,"lean_binary_sha256":fast_sha(lean),
          "ordered_roots":[str(p) for p in roots],"artifact_count":len(records),
          "artifact_manifest_sha256":digest(records)}
    return {**body,"fingerprint":digest(body)}

def topo(nodes):
    by={}
    for n in nodes:
        ident=n.get("id","")
        if not NODE.fullmatch(ident) or ident in by: raise ValueError("invalid or duplicate node id")
        if not isinstance(n.get("dependencies"),list): raise ValueError("dependency list required")
        if any(not NODE.fullmatch(x) for x in n["dependencies"]): raise ValueError("bad dependency id")
        if len(set(n["dependencies"]))!=len(n["dependencies"]): raise ValueError("duplicate dependency")
        by[ident]=n
    order=[]; active=set(); done=set()
    def visit(k):
        if k in done:return
        if k in active:raise ValueError("cycle in proof graph at "+k)
        active.add(k)
        for d in by[k]["dependencies"]:
            if d in by:visit(d)
        active.remove(k);done.add(k);order.append(k)
    for k in by:visit(k)
    return order,by

def artifact_for(module, roots):
    rel=pathlib.Path(*module.split(".")).with_suffix(".olean")
    return next((pathlib.Path(p)/rel for p in roots if (pathlib.Path(p)/rel).is_file()),None)

def execute(lean, store, search_paths, module, text, timeout):
    src=store/(module+".lean"); out=store/(module+".olean"); log=store/(module+".log")
    src.write_text(text);out.unlink(missing_ok=True)
    env={**os.environ,"LEAN_PATH":os.pathsep.join([str(store),*[str(p) for p in search_paths]])}
    t=time.monotonic()
    try:
        r=subprocess.run([str(lean),"--root="+str(store),"-o",str(out),str(src)],cwd=store,
                         env=env,capture_output=True,text=True,errors="replace",timeout=timeout)
        rc=r.returncode; msg=r.stdout+r.stderr
    except subprocess.TimeoutExpired as ex:
        rc=124; raw=(ex.stdout or b"")+(ex.stderr or b"")
        msg=raw.decode(errors="replace") if isinstance(raw,bytes) else raw
    log.write_text(msg)
    result={"exit_code":rc,"elapsed_seconds":round(time.monotonic()-t,3),"files":{}}
    for p in [src,log,out]:
        if p.is_file():result["files"][p.name]=sha(p)
    return result

def proof_audit(lean,store,paths,module,decl,expected,timeout):
    # Reimport from .olean and recheck the explicit expected type in a NEW module.
    a=execute(lean,store,paths,module+"_Audit",
              f"import {module}\nexample : ({expected}) := {decl}\n#print axioms {decl}\n",timeout)
    text=(store/(module+"_Audit.log")).read_text()
    hit=re.search("'"+re.escape(decl)+r"' depends on axioms:\s*\[([^\]]*)\]",text,re.S)
    axioms=({x.strip() for x in hit.group(1).split(",") if x.strip()} if hit else
            set() if "'"+decl+"' does not depend on any axioms" in text else None)
    a["axioms"]=sorted(axioms) if axioms is not None else None
    a["accepted"]=a["exit_code"]==0 and axioms is not None and axioms<=STANDARD and "sorryAx" not in text
    return a

def file_records(receipt):
    for a in receipt.get("attempts",[]):
        for k in ("compile","audit","consumer_compile","consumer_audit"):
            yield from a.get(k,{}).get("files",{}).items()

def receipt_intact(store, r,key):
    return r.get("input_key")==key and all((store/p).is_file() and sha(store/p)==h for p,h in file_records(r))

def candidate_list(n):
    for a in n.get("attempts",[]):yield a
    if not n.get("attempts") or n.get("automatic_fallback"):
        # Backward search through the explicitly selected dependency terms and
        # allowlisted existing lemmas; both polarities are independently attempted.
        for p in ("prove","refute"):
            names=n.get("producers",{}).get(p,[])
            if any(not MOD.fullmatch(x) for x in names):raise ValueError("invalid producer")
            names=names+["{{"+d+"}}" for d in n["dependencies"]]
            if names:yield {"polarity":p,"proof":"by solve_by_elim (maxDepth := 8) only ["+", ".join(names)+"]"}
            for tactic in ("rfl","omega","decide"):
                yield {"polarity":p,"proof":"by "+tactic}

def run_graph(nodes, *,lean,search_paths,store,pin,timeout=45):
    order,by=topo(nodes)
    lean=pathlib.Path(lean).resolve();store=pathlib.Path(store).resolve()
    paths=[pathlib.Path(x).resolve() for x in search_paths]
    store.mkdir(parents=True,exist_ok=True)
    actual=environment_pin(lean,paths); results={}
    root={"schema":"typed-dag-v1","pin":actual,"order":order,"nodes":results,"ledger_auto_update":False}
    valid={"KERNEL_PROOF_ONLY","KERNEL_OK_CONSUMER_EXACT"}
    for k in order:
        n=by[k];r={"id":k,"target":n.get("target"),"dependencies":n["dependencies"],
                   "status":"OPEN","attempts":[],"reused":False}
        results[k]=r
        if actual!=pin or n.get("pin")!=actual["fingerprint"]:
            r["status"]="BLOCKED_PIN_MISMATCH";continue
        if any(d not in by for d in n["dependencies"]):
            r["status"]="BLOCKED_MISSING_DEPENDENCY";continue
        deps={d:results[d] for d in n["dependencies"]}
        if any(a["status"] not in valid for a in deps.values()):
            r["status"]="BLOCKED_FAILED_DEPENDENCY";continue
        imports=n.get("imports",[])
        if (not safe(n.get("target")) or not isinstance(imports,list) or
            any(not MOD.fullmatch(m) or m.startswith("Dag_") for m in imports)):
            r["status"]="BLOCKED_INVALID_SPEC";continue
        origin=n.get("source")
        if origin:
            p=pathlib.Path(origin["path"])
            if not p.is_file() or git_blob(p)!=origin["git_blob"]:
                r["status"]="BLOCKED_SOURCE_MISMATCH";continue
            m=origin.get("module","")
            art=artifact_for(m,actual["ordered_roots"]) if MOD.fullmatch(m) else None
            if m not in imports or art is None or sha(art)!=origin.get("artifact_sha256"):
                r["status"]="BLOCKED_SOURCE_MISMATCH";continue
        consumer=n.get("consumer")
        if consumer and (not origin or not MOD.fullmatch(consumer.get("name","")) or not safe(consumer.get("target"))
                or not safe(consumer.get("application")) or consumer["application"].count("{proof}")!=1
                or consumer["name"] not in consumer["application"]):
            r["status"]="BLOCKED_CONSUMER_SPEC";continue
        deps_identity={d:{"key":v["input_key"],"artifact_sha256":v["artifact_sha256"],"declaration":v["declaration"]} for d,v in deps.items()}
        key=digest({"node":n,"pin":actual,"dependency_artifacts":deps_identity,"engine":sha(__file__)})
        r["input_key"]=key;r["dependency_artifacts"]=deps_identity
        cache=store/("receipt_"+key+".json")
        if cache.is_file():
            old=json.loads(cache.read_text())
            if receipt_intact(store,old,key):
                r.update(old);r["reused"]=True;continue
        base_imports=imports+[a["module"] for a in deps.values()]
        for i,c in enumerate(candidate_list(n)):
            polarity=c.get("polarity");raw=c.get("proof","")
            a={"index":i,"polarity":polarity,"input":raw};r["attempts"].append(a)
            refs=PLACEHOLDER.findall(raw)
            if polarity not in {"prove","refute"} or not safe(raw) or any(x not in deps for x in refs):
                a["status"]="REJECTED_UNSAFE_OR_UNDECLARED_DEPENDENCY";continue
            term=PLACEHOLDER.sub(lambda m:deps[m.group(1)]["declaration"],raw)
            target=n["target"] if polarity=="prove" else "¬ ("+n["target"]+")"
            module="Dag_"+k+"_"+key[:24]+"_"+str(i);decl=module+".witness"
            code="".join("import "+m+"\n" for m in dict.fromkeys(base_imports))
            code+=f"\nset_option maxHeartbeats 200000\nnamespace {module}\ntheorem witness : ({target}) := {term}\nend {module}\n"
            a["compile"]=execute(lean,store,paths,module,code,timeout)
            if a["compile"]["exit_code"]!=0:
                a["status"]="FAILED_OR_TIMEOUT";continue
            a["audit"]=proof_audit(lean,store,paths,module,decl,target,timeout)
            if not a["audit"]["accepted"]:
                a["status"]="REJECTED_AXIOMS_OR_TYPE";continue
            a["status"]="KERNEL_OK_TARGET"
            r.update(module=module,declaration=decl,polarity=polarity,
                     artifact_sha256=sha(store/(module+".olean")),
                     status="KERNEL_REFUTED_EXACT" if polarity=="refute" else "KERNEL_PROOF_ONLY")
            if polarity=="prove" and consumer:
                cm=module+"_Consumer";cd=cm+".discharged"
                application=consumer["application"].replace("{proof}",decl)
                a["consumer_compile"]=execute(lean,store,paths,cm,
                    f"import {module}\nnamespace {cm}\ntheorem discharged : ({consumer['target']}) := {application}\nend {cm}\n",timeout)
                if a["consumer_compile"]["exit_code"]==0:
                    a["consumer_audit"]=proof_audit(lean,store,paths,cm,cd,consumer["target"],timeout)
                if a.get("consumer_audit",{}).get("accepted"):
                    r["status"]="KERNEL_OK_CONSUMER_EXACT";r["consumer_application"]=application
                else:
                    r["status"]="KERNEL_PROOF_CONSUMER_FAILED"
            break
        write_json(cache,r)
    write_json(store/"graph_results.json",root)
    return root

def main():
    p=argparse.ArgumentParser()
    p.add_argument("graph",type=pathlib.Path)
    p.add_argument("--lean",required=True,type=pathlib.Path)
    p.add_argument("--search-path",action="append",default=[])
    p.add_argument("--store",required=True,type=pathlib.Path)
    p.add_argument("--timeout",type=int,default=45)
    args=p.parse_args()
    graph=json.loads(args.graph.read_text())
    r=run_graph(graph["nodes"],lean=args.lean,search_paths=args.search_path,
                store=args.store,pin=graph["pin"],timeout=args.timeout)
    print(json.dumps({k:v["status"] for k,v in r["nodes"].items()},indent=2))
if __name__=="__main__":main()
