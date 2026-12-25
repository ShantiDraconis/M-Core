#!/usr/bin/env python3
"""Job 0: inventory from an existing audit log; never mutate checkout or cache."""
import os,json,re,hashlib,sqlite3,fcntl,subprocess
from pathlib import Path
from datetime import datetime,timezone
root=Path(os.environ.get("MCORE_REPO_DIR","/data/lean-raiz/src"))
volume=Path(os.environ.get("MCORE_VOLUME","/data/lean-raiz"))
volume.mkdir(parents=True,exist_ok=True)
def now(): return datetime.now(timezone.utc).isoformat()
def git(*args): return subprocess.check_output(["git","-C",str(root),*args],text=True).strip()
def write(path,obj):
    tmp=path.with_suffix(".tmp")
    with tmp.open("w") as f:
        json.dump(obj,f,indent=2,ensure_ascii=False); f.flush(); os.fsync(f.fileno())
    os.replace(tmp,path)
def main():
    with (volume/"checkout.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        sha=git("rev-parse","HEAD")
        tc=(root/"lean-toolchain").read_text().strip()
        key=hashlib.sha256((root/"lean-toolchain").read_bytes()+(root/"lakefile.lean").read_bytes()).hexdigest()
        log=Path(os.environ.get("MCORE_BASELINE_LOG",str(volume/key/"build.log")))
        raw=log.read_text(errors="replace")
        run=hashlib.sha256((sha+raw).encode()).hexdigest()
        out=volume/"job0-out"/run; out.mkdir(parents=True,exist_ok=True)
        write(out/"inventory.raw.json",{"schema_version":"raw-1.0","generated_at":now(),"checkout_sha":sha,"log_commit":None,"log_source":"existing_unverified","toolchain":tc,"log_text":raw})
        rules=[("missing manifest","RC-01"),("object file","RC-09"),("environment already contains","RC-07"),("unknown identifier","RC-13"),("unexpected token","RC-12"),("type mismatch","RC-14"),("unsolved goals","RC-20"),("failed to synthesize","RC-16"),("timeout","RC-24"),("rpc failed","RC-23")]
        errors=[]; clusters={}
        for i,line in enumerate(raw.splitlines()):
            m=re.match(r"^(?:error:\s*)?([^:]+\.lean):(\d+):(\d+):\s*(?:error:\s*)?(.*)$",line.strip())
            if not m and not line.strip().startswith("error:"): continue
            msg=m.group(4) if m else line.strip()
            rc=next((c for s,c in rules if s in msg.lower()),"RC-00")
            normalized=re.sub(r"\b\d+\b","N",msg)
            sig=hashlib.sha256(normalized.encode()).hexdigest()
            cid=rc+"-"+sig[:16]
            eid=hashlib.sha256((run+str(i)).encode()).hexdigest()
            e={"id":eid,"file":m.group(1) if m else None,"line":int(m.group(2)) if m else None,"col":int(m.group(3)) if m else None,"message":msg,"signature":sig,"root_cause_id":cid,"state":"CLASSIFIED","evidence_state":"hypothesis"}
            errors.append(e)
            c=clusters.setdefault(cid,{"id":cid,"code":rc,"evidence_state":"hypothesis","affected":[]})
            c["affected"].append(eid)
        for c in clusters.values(): c["count"]=len(c["affected"])
        graph={}
        for name in git("ls-files","--","*.lean").splitlines():
            p=root/name
            if not p.is_file(): continue
            graph[name]=re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)",p.read_text(errors="replace"),re.M)
        counters={"observed_diagnostics":len(errors),"candidate_clusters":len(clusters),"unclassified":sum(e["root_cause_id"].startswith("RC-00") for e in errors),"confirmed":0,"remaining_global":None}
        with sqlite3.connect(volume/"job0-inventory.db") as db:
            db.execute("CREATE TABLE IF NOT EXISTS snapshots (id TEXT PRIMARY KEY, payload TEXT)")
            db.execute("INSERT OR IGNORE INTO snapshots VALUES (?,?)",(run,json.dumps({"errors":errors,"clusters":clusters,"counters":counters})))
        write(out/"inventory.json",{"failures":errors,"root_causes":list(clusters.values()),"coverage":"partial"})
        write(out/"root_causes.json",list(clusters.values()))
        write(out/"module_graph.json",{"imports_unresolved":graph,"coverage":"partial"})
        write(out/"checkpoint.json",{"checkout_sha":sha,"log_commit":None,"run":run,"counters":counters})
        write(out/"counters.json",counters)
        print(json.dumps(counters))
if __name__=="__main__": main()
