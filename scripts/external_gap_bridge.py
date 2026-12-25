"""Evidence-first external theorem intake. No automatic proof promotion."""
import argparse, hashlib, json, pathlib, subprocess
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("record", type=pathlib.Path)
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    args=ap.parse_args()
    r=json.loads(args.record.read_text())
    required=("gap_id","target_statement","target_file","source_url","source_revision","source_file","source_sha256","source_statement","hypotheses","correspondence","dependencies")
    missing=[k for k in required if k not in r or r[k] is None or r[k]==""]
    if missing: raise SystemExit("Missing: "+", ".join(missing))
    root=args.root.resolve()
    def local(name):
        p=(root/r[name]).resolve()
        if not p.is_relative_to(root) or not p.is_file(): raise SystemExit("Invalid file: "+name)
        return p
    source=local("source_file")
    target=local("target_file")
    if digest(source)!=r["source_sha256"]: raise SystemExit("Source hash mismatch")
    if r["gap_id"] in r["dependencies"]: raise SystemExit("Direct circular dependency")
    result={"gap_id":r["gap_id"],"state":"EVIDENCE_INTAKE_ONLY","source_sha256":digest(source),"target_sha256":digest(target),"commit":subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip(),"pending":["verify source provenance","audit transitive dependencies","prove correspondence in Lean","compile target","audit transitive axioms","verify statement fidelity"],"terminal_certified":False}
    print(json.dumps(result,indent=2))
if __name__=="__main__":
    main()
