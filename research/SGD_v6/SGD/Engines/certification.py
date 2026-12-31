"""Fail-closed kernel replay of generated, candidate Lean source files."""
import hashlib, pathlib, re, subprocess, json, os
ALLOWED={"propext","Classical.choice","Quot.sound"}
def axiom_audit_ok(output,expected):
    if "sorryAx" in output or re.search(r'(?m)^.*error:',output):return False
    p=re.escape("'"+expected+"'")
    if re.search(p+r" does not depend on any axioms",output):return True
    m=re.search(p+r" depends on axioms: \[([^\]]*)\]",output,re.S)
    if not m:return False
    return {x.strip() for x in m[1].split(",") if x.strip()}<=ALLOWED
def sha256(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def reusable_certificate(source,expected,output_dir,dependency_fingerprint):
    if not dependency_fingerprint:return None
    s=pathlib.Path(source);out=pathlib.Path(output_dir);mod=s.stem;p=out/(mod+".certificate.json")
    if not p.exists() or not s.exists():return None
    try:
        r=json.loads(p.read_text())
        if r.get("status")!="KERNEL_OK_GENERATED_TRANSPORT" or r.get("declaration")!=expected or r.get("source_sha256")!=sha256(s) or r.get("dependency_fingerprint")!=dependency_fingerprint:return None
        for suffix,key in [(".olean","artifact_sha256"),(".compile.log","compile_log_sha256"),(".checker.log","checker_log_sha256")]:
            f=out/(mod+suffix)
            if not f.is_file() or r.get(key)!=sha256(f):return None
        if not axiom_audit_ok((out/(mod+".compile.log")).read_text(),expected):return None
        return {**r,"reused_hash_verified":True}
    except (ValueError,OSError):return None

def verify(source,expected,lean_path,lean_bin,output_dir,timeout=120,dependency_fingerprint=None,reuse=False):
    s=pathlib.Path(source).resolve();out=pathlib.Path(output_dir).resolve();out.mkdir(parents=True,exist_ok=True)
    mod=s.stem
    if reuse:
        prior=reusable_certificate(s,expected,out,dependency_fingerprint)
        if prior:return prior
    env=os.environ.copy();env["PATH"]=str(pathlib.Path(lean_bin).resolve())+":"+env["PATH"]
    env["LEAN_PATH"]=str(out)+":"+lean_path
    artifact=out/(mod+".olean");ile=out/(mod+".ilean")
    log=out/(mod+".compile.log");ch=out/(mod+".checker.log")
    def run(cmd,p):
        try:
            with p.open("w") as f:return subprocess.run(cmd,cwd=s.parent,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout).returncode
        except subprocess.TimeoutExpired:return 124
    c=run(["lean","-j1","-o",str(artifact),"-i",str(ile),s.name],log)
    a=c==0 and axiom_audit_ok(log.read_text(),expected)
    k=run(["leanchecker",mod],ch) if a else None
    # Scope: generated theorem in its actual imported model, never terminal by default.
    result={"module":mod,"declaration":expected,"dependency_fingerprint":dependency_fingerprint,"reused_hash_verified":False,"source_sha256":sha256(s),"compile_exit":c,"axiom_audit_pass":a,"leanchecker_exit":k,"status":"KERNEL_OK_GENERATED_TRANSPORT" if a and k==0 else "REPLAY_FAILED_OR_BLOCKED","terminal_discharge":False,"compile_log_sha256":sha256(log)}
    if artifact.exists():result["artifact_sha256"]=sha256(artifact)
    if ch.exists():result["checker_log_sha256"]=sha256(ch)
    (out/(mod+".certificate.json")).write_text(json.dumps(result,indent=2)+"\n")
    return result
