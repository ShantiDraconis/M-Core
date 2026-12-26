"""Bounded proof/refutation research runner. Never writes the hypothesis ledger.

A research task identifies the exact proposition and, for a consumer discharge, its
source blob and explicit application. Candidate tactics/terms are authored by the
research worker. The runner evaluates both polarities, independently reimports the
artifact and checks transitive axioms. Failures remain explicit OPEN obligations.
Only allow trusted, locally authored Lean snippets; this is not a security sandbox.
"""
from __future__ import annotations
import argparse, hashlib, json, os, pathlib, re, subprocess, time

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|run_tac|run_cmd|elab|macro|set_option)\b|#(?:eval|exit|check|print)")
ID = re.compile(r"^[A-Za-z0-9_-]{1,100}$")
MOD = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")

def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def git_blob(p):
    b = pathlib.Path(p).read_bytes()
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
def write_json(p, d):
    p = pathlib.Path(p)
    temp = p.with_suffix(p.suffix+".tmp")
    temp.write_text(json.dumps(d, ensure_ascii=False, indent=2)+"\n")
    temp.replace(p)
def safe(s): return isinstance(s,str) and bool(s.strip()) and not FORBIDDEN.search(s)
def run_lean(lean, source, path, timeout, workdir, extra_paths=()):
    source = pathlib.Path(source).resolve(); path=pathlib.Path(path).resolve()
    path.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(path),str(pathlib.Path(workdir).resolve()),*[str(x) for x in extra_paths],env.get("LEAN_PATH","")])
    log = path/(source.stem+".log")
    artifact = path/(source.stem+".olean")
    artifact.unlink(missing_ok=True)
    t=time.monotonic()
    try:
        r=subprocess.run([str(lean), "--root="+str(path), "-o",str(artifact),str(source)],
                         cwd=path, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=timeout, errors="replace")
        result={"rc":r.returncode,"log":str(log),"elapsed":round(time.monotonic()-t,3)}
        log.write_text(r.stdout)
    except subprocess.TimeoutExpired as ex:
        raw=ex.stdout or ""
        log.write_text(raw.decode(errors="replace") if isinstance(raw,bytes) else raw)
        result={"rc":124,"timeout":True,"log":str(log),"elapsed":round(time.monotonic()-t,3)}
    result["source"]=str(source)
    result["source_sha256"]=sha(source)
    result["log_sha256"]=sha(log)
    if artifact.exists():
        result["artifact"]=str(artifact)
        result["artifact_sha256"]=sha(artifact)
    return result

def audited(lean,path, module, name, expected_type, timeout, workdir):
    # Independent reimport. The exact type is tested again, not read from tactic output.
    file=path/("Audit"+module+".lean")
    file.write_text(f"import {module}\n\nexample : ({expected_type}) := {name}\n#print axioms {name}\n")
    r=run_lean(lean,file,path,timeout,workdir)
    txt=pathlib.Path(r["log"]).read_text()
    match=re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",txt,re.S)
    if match: ax={x.strip() for x in match.group(1).split(",") if x.strip()}
    elif f"'{name}' does not depend on any axioms" in txt: ax=set()
    else: ax=None
    r["axioms"]=sorted(ax) if ax is not None else None
    r["accepted"]=r["rc"]==0 and ax is not None and ax<=STANDARD and "sorryAx" not in txt and "error:" not in txt
    return r

def automatic_attempts(t):
    """Generate both polarities from the exact target. Search is bounded and optional.
    Published mathematical decompositions can supply named typed producers; a missing
    lemma is never inserted as an assumption. Domain worker scripts may precede this
    fallback. The engine does not use paid models or claim completeness.
    """
    producers=t.get("producers",{})
    if not isinstance(producers,dict): raise ValueError("producers must be keyed by polarity")
    for polarity in ("prove","refute"):
        names=producers.get(polarity,[])
        if any(not MOD.fullmatch(n) for n in names): raise ValueError("invalid producer name")
        if names:
            yield dict(name="auto_"+polarity+"_compose",polarity=polarity,
                       proof="by solve_by_elim (maxDepth := 8) only ["+", ".join(names)+"]")
        for tactic in ("rfl","omega","decide"):
            yield dict(name="auto_"+polarity+"_"+tactic,polarity=polarity,proof="by "+tactic)

def imported_fingerprint(lean, workdir, modules):
    prefix=subprocess.run([str(lean),"--print-prefix"],capture_output=True,text=True,check=True).stdout.strip()
    paths=[pathlib.Path(workdir), *[pathlib.Path(x) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x],pathlib.Path(prefix)/"lib/lean"]
    ret={}
    for m in modules:
        rel=pathlib.Path(*m.split(".")).with_suffix(".olean")
        p=next((d/rel for d in paths if (d/rel).is_file()),None)
        ret[m]={"path":str(p.resolve()),"sha256":sha(p)} if p else None
    return ret

def intact_receipt(receipt, key):
    if receipt.get("input_key")!=key:return False
    for a in receipt.get("attempts",[]):
        for k in ("kernel","audit","consumer_kernel","consumer_audit"):
            if k not in a:continue
            c=a[k]
            for label in ("source","log","artifact"):
                if label+"_sha256" not in c:continue
                p=pathlib.Path(c.get(label,""))
                if not p.is_file() or sha(p)!=c[label+"_sha256"]:return False
    return True

def run_task(t, *, lean, workdir, dependency_fingerprint, timeout=45):
    if not ID.fullmatch(t["id"]) or t["route"] not in {"published","new"}:
        raise ValueError("invalid task ID or route")
    if not dependency_fingerprint:
        raise ValueError("pinned dependency fingerprint required")
    if not safe(t["target"]) or not all(MOD.fullmatch(x) for x in t["imports"]):
        raise ValueError("invalid target or module")
    workdir=pathlib.Path(workdir).resolve()
    root=workdir/t["id"];root.mkdir(parents=True,exist_ok=True)
    receipt={"id":t["id"],"route":t["route"],"target":t["target"],
             "original_source":t.get("source"),"dependency_fingerprint":dependency_fingerprint,
             "attempts":[],"proof":None,"polarity":None,"status":"OPEN",
             "ledger_auto_update":False}
    def finish():
        write_json(root/"result.json",receipt)
        return receipt
    source=t.get("source")
    if source:
        if not pathlib.Path(source["path"]).is_file() or git_blob(source["path"])!=source["git_blob"]:
            receipt["status"]="BLOCKED_SOURCE_MISMATCH";return finish()
    consumer=t.get("consumer")
    if consumer and (not source or not MOD.fullmatch(consumer["name"]) or
          not safe(consumer["target"]) or not safe(consumer["application"]) or
          consumer["application"].count("{proof}")!=1 or
          consumer["name"] not in consumer["application"]):
        receipt["status"]="BLOCKED_CONSUMER_SPEC";return finish()
    lean=pathlib.Path(lean).resolve()
    version=subprocess.run([str(lean),"--version"],capture_output=True,text=True,check=True).stdout.strip()
    receipt["lean_version"]=version
    receipt["imported_artifacts"]=imported_fingerprint(lean,workdir,t["imports"])
    key=hashlib.sha256(json.dumps({"task":t,"engine_sha256":sha(pathlib.Path(__file__)),"version":version,"lean_binary_sha256":sha(lean),"dependency_fingerprint":dependency_fingerprint,"imports":receipt["imported_artifacts"]},sort_keys=True,ensure_ascii=False).encode()).hexdigest()
    receipt["input_key"]=key
    receipt["reused"]=False
    if (root/"result.json").exists():
        previous=json.loads((root/"result.json").read_text())
        if intact_receipt(previous,key):
            previous["reused"]=True
            return previous
    candidates = list(t["attempts"])
    if not candidates or t.get("automatic_fallback",False):
        candidates.extend(automatic_attempts(t))
    for c in candidates:
        if not ID.fullmatch(c["name"]) or c["polarity"] not in {"prove","refute"}:
            raise ValueError("invalid attempt")
        polar=c["polarity"]; target=t["target"] if polar=="prove" else "¬ ("+t["target"]+")"
        a={"name":c["name"],"polarity":polar,"exact_target":target,"proof_input":c["proof"]}
        receipt["attempts"].append(a)
        if not safe(c["proof"]):
            a["status"]="REJECTED_UNSAFE_OR_PLACEHOLDER";continue
        folder=root/("attempt_"+c["name"]);folder.mkdir(exist_ok=True)
        src=folder/"Candidate.lean"; proof=c["proof"]
        # Candidate names are fixed; no source text is used as a shell command.
        imports="".join("import "+m+"\n" for m in t["imports"])
        src.write_text(imports+"\nset_option maxHeartbeats 200000\nnamespace ResearchCandidate\ntheorem witness : ("+target+") := "+proof+"\nend ResearchCandidate\n")
        a["kernel"]=run_lean(lean,src,folder,timeout,workdir)
        if a["kernel"]["rc"]!=0:
            a["status"]="FAILED_OR_TIMEOUT";continue
        a["audit"]=audited(lean,folder,"Candidate","ResearchCandidate.witness",target,timeout,workdir)
        if not a["audit"]["accepted"]:
            a["status"]="REJECTED_AXIOMS_OR_TYPE";continue
        a["status"]="KERNEL_OK_TARGET";receipt["proof"]={"declaration":"ResearchCandidate.witness","source":str(src),"artifact":str(folder/"Candidate.olean"),"sha256":sha(folder/"Candidate.olean"),"type":target}
        receipt["polarity"]=polar
        if polar=="refute":
            receipt["status"]="KERNEL_REFUTED_EXACT";return finish()
        receipt["status"]="KERNEL_PROOF_ONLY"
        if consumer:
            cs=folder/"Consumer.lean"
            app=consumer["application"].replace("{proof}","ResearchCandidate.witness")
            cs.write_text("import Candidate\nnamespace ResearchConsumer\ntheorem discharged : ("+consumer["target"]+") := "+app+"\nend ResearchConsumer\n")
            a["consumer_kernel"]=run_lean(lean,cs,folder,timeout,workdir)
            if a["consumer_kernel"]["rc"]==0:
                a["consumer_audit"]=audited(lean,folder,"Consumer","ResearchConsumer.discharged",consumer["target"],timeout,workdir)
                if a["consumer_audit"]["accepted"]:
                    receipt["status"]="KERNEL_OK_CONSUMER_EXACT"
                    receipt["consumer"]={"name":consumer["name"],"application":app,"type":consumer["target"],"artifact_sha256":sha(folder/"Consumer.olean")}
        return finish()
    return finish()

def main():
    p=argparse.ArgumentParser()
    p.add_argument("tasks",type=pathlib.Path);p.add_argument("--lean",required=True,type=pathlib.Path)
    p.add_argument("--workdir",required=True,type=pathlib.Path);p.add_argument("--fingerprint",required=True)
    p.add_argument("--timeout",type=int,default=45)
    a=p.parse_args()
    tasks=json.loads(a.tasks.read_text()); results=[]
    for t in tasks:results.append(run_task(t,lean=a.lean,workdir=a.workdir,dependency_fingerprint=a.fingerprint,timeout=a.timeout))
    write_json(a.workdir/"research_results.json",results)
    print(json.dumps([{"id":x["id"],"route":x["route"],"target":x["target"],"status":x["status"],"polarity":x["polarity"]} for x in results],ensure_ascii=False,indent=2))
if __name__=="__main__":main()
