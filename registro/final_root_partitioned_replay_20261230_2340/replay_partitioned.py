#!/usr/bin/env python3
"""Replay native FINAL_ROOT dependency blocks, with hash-based checkpoints.
Run from atk-kernel with the pinned Lean 4.35 toolchain and Mathlib cache.
No downloads, deployment, or implicit assumption of a terminal witness.
"""
import argparse, hashlib, json, os, pathlib, re, subprocess, time
BLOCKS = [
 ("cook_1_tableau", ["ATK.CookLevinTableau"]),
 ("cook_2_reduction_generation", ["ATK.CookLevinReducao","ATK.CookLevinGerador"]),
 ("cook_3_NP", ["ATK.CookLevinNP"]),
 ("root_1_real_types", ["ATK.ClosedMathReal","ATK.FinalRootSpec"]),
 ("root_2_consumers", ["ATK.TerminalReductionDelta","ATK.CadeiaCompleta","ATK.TerminalWitnesses"]),
 ("root_3_eleven", ["ATK.Oraculo.Folhas20261229","ATK.Oraculo.FolhasLEGI20261230"]),
 ("root_4_exact_LEGI_bridge", ["ATK.Oraculo.FolhasLEGIBridge20261230"])]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic_json(p,x):
    t=p.with_suffix(".tmp");t.write_text(json.dumps(x,indent=2,ensure_ascii=False)+"\n");t.replace(p)
def main():
    q=argparse.ArgumentParser();q.add_argument("--checkpoint",required=True);q.add_argument("--timeout",type=int,default=120);q.add_argument("--checker-timeout",type=int,default=120);q.add_argument("--force",action="store_true");a=q.parse_args()
    root=pathlib.Path.cwd();cp=pathlib.Path(a.checkpoint).resolve();cp.parent.mkdir(parents=True,exist_ok=True)
    out=cp.parent/"replay-logs";out.mkdir(exist_ok=True);lib=root/".lake/build/lib/lean"
    env=os.environ.copy();paths=[lib]+sorted(root.glob(".lake/packages/**/.lake/build/lib/lean"))
    env["LEAN_PATH"]=os.pathsep.join(map(str,paths));version=subprocess.check_output(["lean","--version"],text=True,env=env).strip()
    if "4.35.0" not in version: raise SystemExit("wrong Lean toolchain")
    manifest={"lean":version,"lake_manifest_sha256":sha(root/"lake-manifest.json")}
    saved=json.loads(cp.read_text()) if cp.exists() else {"environment":manifest,"modules":{}}
    if saved.get("environment")!=manifest: saved={"environment":manifest,"modules":{}}
    def module_path(n,ext):return lib/(n.replace(".","/")+ext)
    def dep_hashes(s):
        ds={}
        for d in re.findall(r"^import\s+([A-Za-z0-9_.]+)",s.read_text(),re.M):
            p=next((x/(d.replace(".","/")+".olean") for x in paths if (x/(d.replace(".","/")+".olean")).is_file()),None)
            if p is None: raise RuntimeError("missing import artifact "+d)
            ds[d]=sha(p)
        return ds
    for block,modules in BLOCKS:
      for n in modules:
        p=root/(n.replace(".","/")+".lean");o=module_path(n,".olean");i=module_path(n,".ilean")
        if not p.is_file(): raise SystemExit("missing source "+str(p))
        ds=dep_hashes(p);fp={"source_sha256":sha(p),"imports":ds};old=saved["modules"].get(n,{})
        if not a.force and old.get("fingerprint")==fp and o.is_file() and i.is_file() and old.get("olean_sha256")==sha(o) and old.get("ilean_sha256")==sha(i) and old.get("compile_exit")==0 and old.get("leanchecker_exit")==0:
            print(block,n,"REUSED",flush=True);continue
        o.parent.mkdir(parents=True,exist_ok=True)
        log=out/(n+".lean.log");ck=out/(n+".checker.log")
        def run(cmd,path,limit):
            t=time.monotonic()
            with path.open("wb") as f:
                try: code=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=limit).returncode
                except subprocess.TimeoutExpired: code=124
            return code,round(time.monotonic()-t,3)
        rc,t=run(["lean","-j1","-DmaxHeartbeats=10000000","-o",str(o),"-i",str(i),str(p)],log,a.timeout)
        entry={"block":block,"fingerprint":fp,"compile_exit":rc,"compile_seconds":t,"compile_log_sha256":sha(log)}
        if rc==0:
            cc,ct=run(["leanchecker",n],ck,a.checker_timeout);entry.update(leanchecker_exit=cc,checker_seconds=ct,checker_log_sha256=sha(ck),olean_sha256=sha(o),ilean_sha256=sha(i))
        saved["modules"][n]=entry;atomic_json(cp,saved);print(block,n,entry,flush=True)
        if rc!=0 or entry.get("leanchecker_exit")!=0:raise SystemExit("BLOCKED "+n)
    print("All blocks certified; terminal proposition remains conditional on its actual witnesses.")
if __name__=="__main__":main()
