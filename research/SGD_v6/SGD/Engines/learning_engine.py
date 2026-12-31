"""Keep investigative observations separate from locally replayed proofs."""
from pathlib import Path
import json
from .certification import axiom_audit_ok,sha256
def integrate_generated_certificate(result,knowledge_path,investigative_path):
    path=Path(investigative_path)
    evidence=Path(knowledge_path).parent
    mod=result.get("module","")
    if mod and mod.replace("_","").isalnum():
        try:
            artifact=evidence/(mod+".olean");source=evidence/(mod+".lean");log=evidence/(mod+".compile.log");check=evidence/(mod+".checker.log")
            cert=json.loads((evidence/(mod+".certificate.json")).read_text())
            if (result.get("status")=="KERNEL_OK_GENERATED_TRANSPORT" and result.get("compile_exit")==0 and result.get("leanchecker_exit")==0 and result.get("axiom_audit_pass") is True and result.get("terminal_discharge") is False and
                all(result.get(k)==cert.get(k) for k in ("source_sha256","artifact_sha256","compile_log_sha256","checker_log_sha256","declaration","status")) and
                result.get("source_sha256")==sha256(source) and result.get("artifact_sha256")==sha256(artifact) and result.get("compile_log_sha256")==sha256(log) and result.get("checker_log_sha256")==sha256(check) and
                axiom_audit_ok(log.read_text(),result["declaration"])):
                path=Path(knowledge_path)
        except (ValueError,OSError,KeyError):pass
    path.parent.mkdir(parents=True,exist_ok=True)
    existing=[json.loads(x) for x in path.read_text().splitlines()] if path.exists() else []
    if any(x.get("source_sha256")==result.get("source_sha256") and x.get("status")==result.get("status") for x in existing):return False
    with path.open("a") as f:f.write(json.dumps(result,sort_keys=True)+"\n")
    return True
