#!/usr/bin/env python3
"""Reconcile two exact exported legacy Horn multisets, preserving rule identity.

This is a source-level diagnosis. A missing rule is never emitted as a proved
current theorem merely because it existed in the old graph.
"""
import collections
import hashlib
import json
import re
import sys
import subprocess
from pathlib import Path


def logical(rule):
    return tuple(sorted(set(rule["premises"]))), rule["conclusion"]


def occurrence(rule):
    file, _, name = rule["reference"].partition(" ")
    return (*logical(rule), file.rsplit(":", 1)[0], name)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def source_closure(root, path):
    paths, todo = {}, [path]
    while todo:
        p = todo.pop()
        if p in paths:
            continue
        f = root / p
        paths[p] = sha(f)
        if f.exists():
            todo.extend("atk-kernel/" + n.replace(".", "/") + ".lean"
                        for n in re.findall(r"^import\s+(\S+)", f.read_text(), re.M)
                        if n.startswith("ATK."))
    return paths


def source_signature(root, path, name):
    """Compare original source syntax, NOT the elaborated Lean type."""
    p = root / path
    if not p.exists():
        return []
    name = name.split(".")[-1]
    result = []
    for m in re.finditer(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected )*(?:theorem|lemma)\s+"
                         + re.escape(name) + r"(?=\s|\(|\{|:)([\s\S]*?):=", p.read_text()):
        sig=m.group(1)
        depth=0;cut=-1
        for i,ch in enumerate(sig):
            if ch in "([{⟨":depth+=1
            elif ch in ")]}⟩":depth-=1
            elif ch==":" and depth==0 and sig[i+1:i+2]!="=":cut=i;break
        if cut>=0:
            result.append((" ".join(sig[:cut].split())," ".join(sig[cut+1:].split())))
    return result


def filter_states(root, paths):
    script = """import importlib.util,json,sys
sp=importlib.util.spec_from_file_location('dp','atk-kernel/mcnf/dependencias_preenchidas.py')
m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
ext=m.importa_externo()
print(json.dumps({n:{'kernel':m.kernel(n),'external':n in ext} for n in json.load(sys.stdin)}))
"""
    mods=[p.removeprefix('atk-kernel/').removesuffix('.lean').replace('/','.') for p in paths]
    r=subprocess.run([sys.executable,'-c',script],cwd=root,input=json.dumps(mods),
                     text=True,capture_output=True,check=True)
    data=json.loads(r.stdout)
    return {p:data[m] for p,m in zip(paths,mods)}


def normalized_hash(premises, conclusion):
    return hashlib.sha256(json.dumps([list(premises),conclusion],
        ensure_ascii=False,separators=(',',':')).encode()).hexdigest()


def config_hashes(root):
    paths=['atk-kernel/mcnf/fechamento_equivalencia.py',
           'atk-kernel/mcnf/dependencias_preenchidas.py',
           'registro/KERNEL_DELTA.json','registro/GLOBAL_STATE.json',
           'registro/ROTAS_ORACULO.json','atk-kernel/ATK/RotasOraculo.lean',
           'atk-kernel/audits/provenance.json',
           'atk-kernel/lean-toolchain','atk-kernel/lake-manifest.json']
    return {p:sha(root/p) for p in paths}


def reconcile(old, current, old_root, current_root):
    A=collections.Counter(occurrence(r) for r in old["rules"])
    B=collections.Counter(occurrence(r) for r in current["rules"])
    lA=collections.Counter(logical(r) for r in old["rules"])
    lB=collections.Counter(logical(r) for r in current["rules"])
    old_only=A-B;new_only=B-A
    module_paths=sorted({k[2] for k in old_only}|{k[2] for k in new_only})
    md={}
    old_filters=filter_states(old_root,module_paths)
    new_filters=filter_states(current_root,module_paths)
    for p in module_paths:
        oc=source_closure(old_root,p);nc=source_closure(current_root,p)
        md[p]={"old_source_sha256":sha(old_root/p),"current_source_sha256":sha(current_root/p),
               "changed_transitive_sources":sorted(k for k in set(oc)|set(nc) if oc.get(k)!=nc.get(k)),
               "old_closure_count":len(oc),"current_closure_count":len(nc),
               "old_filter":old_filters[p],"current_filter":new_filters[p]}
    rows=[]
    for direction, diff in [("old_only",old_only),("current_only",new_only)]:
        opposite=B if direction=="old_only" else A
        for (prem,concl,p,n),count in sorted(diff.items()):
            d=md[p]
            osig=source_signature(old_root,p,n);nsig=source_signature(current_root,p,n)
            same_decl=any(k[2:]==(p,n) for k in opposite)
            if d["current_source_sha256"] is None:cat="SOURCE_REMOVED"
            elif d["old_source_sha256"] is None:cat="SOURCE_ADDED"
            elif same_decl:
                if any(k[0]==prem and k[2:]==(p,n) for k in opposite):
                    cat="NORMALIZED_CONCLUSION_CHANGED"
                elif any(k[1]==concl and k[2:]==(p,n) for k in opposite):
                    cat="NORMALIZED_HYPOTHESIS_CHANGED"
                else:cat="NORMALIZED_SIGNATURE_CHANGED"
            elif osig and nsig and osig==nsig:
                before,after=old_filters[p],new_filters[p]
                if before['external']!=after['external']:cat="EXTERNAL_FILTER_CHANGED"
                elif (before['kernel'] in ["COMPILADO","ACEITO_NO_FECHO_AUDITADO"])!=(after['kernel'] in ["COMPILADO","ACEITO_NO_FECHO_AUDITADO"]):
                    cat="KERNEL_CERT_FILTER_CHANGED"
                else:cat="NORMALIZATION_OR_EXTRACTION_CHANGED"
            elif osig and nsig:
                cats=[]
                if {s[0] for s in osig}!={s[0] for s in nsig}:cats.append("HYPOTHESIS")
                if {s[1] for s in osig}!={s[1] for s in nsig}:cats.append("CONCLUSION")
                cat="RAW_"+"_AND_".join(cats)+"_CHANGED"
            elif osig:cat="OLD_DECLARATION_NOT_FOUND_BY_CURRENT_SOURCE_READER"
            elif nsig:cat="CURRENT_DECLARATION_NOT_FOUND_BY_OLD_SOURCE_READER"
            else:cat="SOURCE_READER_UNRESOLVED"
            rows.append({"direction":direction,"premises":list(prem),"conclusion":concl,
                        "path":p,"theorem":n,"occurrences":count,"classification":cat,
                        "source_unchanged":d["old_source_sha256"]==d["current_source_sha256"],
                        "closure_unchanged":not d["changed_transitive_sources"],
                        "old_raw_signatures":osig,"current_raw_signatures":nsig,
                        "old_filter":old_filters[p],"current_filter":new_filters[p],
                        "normalized_sha256":normalized_hash(prem,concl)})
    def identities(C):return [{"premises":list(k[0]),"conclusion":k[1],"path":k[2],"theorem":k[3],"occurrences":n,"normalized_sha256":normalized_hash(k[0],k[1])}
                               for k,n in sorted(C.items())]
    counts={"old_occurrences":sum(A.values()),"current_occurrences":sum(B.values()),
            "preserved_occurrences":sum((A&B).values()),"old_only_occurrences":sum(old_only.values()),
            "current_only_occurrences":sum(new_only.values()),"old_logical_unique":len(lA),
            "current_logical_unique":len(lB),"logical_intersection":len(lA.keys()&lB.keys()),
            "logical_old_only":len(lA.keys()-lB.keys()),"logical_current_only":len(lB.keys()-lA.keys()),
            "old_logical_duplicates":sum(lA.values())-len(lA),"current_logical_duplicates":sum(lB.values())-len(lB)}
    assert counts["old_occurrences"]==counts["preserved_occurrences"]+counts["old_only_occurrences"]
    assert counts["current_occurrences"]==counts["preserved_occurrences"]+counts["current_only_occurrences"]
    categories={d:dict(collections.Counter(row["classification"] for row in rows if row["direction"]==d))
                    for d in ["old_only","current_only"]}
    return {"schema":"mcore.horn.source-reconciliation.v1","scope":"Normalized legacy extractor output, multiset occurrence identity includes source theorem and path, logical set identity ignores declaration. Source and closure differences do not prove rule invalidity. No missing rule is silently restored.",
            "counts":counts,"classification_distinct_occurrences":categories,
            "configuration_sha256":{"old":config_hashes(old_root),"current":config_hashes(current_root)},
            "preserved":identities(A&B),"differences":rows,"module_diagnostics":md}


if __name__=="__main__":
    old,cur,oroot,croot,out=map(Path,sys.argv[1:6])
    result=reconcile(json.loads(old.read_text()),json.loads(cur.read_text()),oroot,croot)
    result["old_snapshot_sha256"]=sha(old);result["current_snapshot_sha256"]=sha(cur)
    if len(sys.argv)>7:
        result["old_pin"]=sys.argv[6];result["current_pin"]=sys.argv[7]
    out.write_text(json.dumps(result,ensure_ascii=False,indent=1)+"\n")
    print(json.dumps(result["counts"],ensure_ascii=False))
    print(json.dumps(result["classification_distinct_occurrences"],ensure_ascii=False))
