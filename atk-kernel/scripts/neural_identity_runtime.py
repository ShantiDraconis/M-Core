import os, json, sqlite3, hashlib, math, re, time, signal, resource
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
U=ROOT/"universal"
STOP=False
def stop(*args):
    global STOP
    STOP=True
signal.signal(signal.SIGTERM,stop)
signal.signal(signal.SIGINT,stop)
class CycleTimeout(Exception): pass
def timeout(*args): raise CycleTimeout("cycle deadline")
signal.signal(signal.SIGALRM,timeout)
def stopped():
    return STOP or os.getenv("STOP_AUTONOMY")=="1" or (state/"STOP_AUTONOMY").exists()
def sha(b): return hashlib.sha256(b).hexdigest()
def emit(event,**kw): print(json.dumps(dict(event=event,**kw)),flush=True)
def feature(v):
    x=[0.]*64
    for t in re.findall(r"\w+",json.dumps(v,ensure_ascii=False,separators=(",",":")).lower()):
        a=2166136261
        for c in t: a=((a^ord(c))*16777619)&0xffffffff
        x[a%64]+=1
    n=math.sqrt(sum(a*a for a in x)) or 1
    return [a/n for a in x]
def project(x,w):
    z=[math.tanh(sum(a*b for a,b in zip(row,x))) for row in w["encoder"]]
    y=[sum(a*b for a,b in zip(row,z)) for row in w["decoder"]]
    return z,sum((a-b)**2 for a,b in zip(x,y))
state=Path(os.environ.get("IDENTITY_STATE_DIR","/data"))
if not state.is_mount() and os.getenv("ALLOW_EPHEMERAL_TEST")!="1":
    emit("INFRA_FAULT",reason="persistent mount required"); raise SystemExit(2)
state.mkdir(parents=True,exist_ok=True)
db=sqlite3.connect(state/"identity.sqlite",timeout=5)
db.execute("PRAGMA journal_mode=WAL")
db.execute("PRAGMA foreign_keys=ON")
db.execute("PRAGMA synchronous=FULL")
db.execute("PRAGMA busy_timeout=5000")
db.executescript("""CREATE TABLE IF NOT EXISTS snapshots(key TEXT PRIMARY KEY, source TEXT, input_sha256 TEXT, model_sha256 TEXT, schema_version INTEGER, toolchain_hash TEXT, created TEXT DEFAULT CURRENT_TIMESTAMP, metrics TEXT);
CREATE TABLE IF NOT EXISTS embeddings(key TEXT REFERENCES snapshots(key), record_id TEXT, latent TEXT, error REAL, PRIMARY KEY(key,record_id));
CREATE TABLE IF NOT EXISTS events(id INTEGER PRIMARY KEY, kind TEXT, detail TEXT, created TEXT DEFAULT CURRENT_TIMESTAMP);
CREATE TABLE IF NOT EXISTS jobs(key TEXT PRIMARY KEY, status TEXT CHECK(status IN ('pending','running','verified','rejected')), attempts INTEGER DEFAULT 0 CHECK(attempts BETWEEN 0 AND 2));""")
def cycle():
    modelraw=(U/"NEURAL_IDENTITY_CHECKPOINT_V1.json").read_bytes()
    model=json.loads(modelraw); w=model["weights"]
    if len(w["encoder"])!=8 or any(len(r)!=64 for r in w["encoder"]) or len(w["decoder"])!=64 or any(len(r)!=8 for r in w["decoder"]): raise ValueError("model shape")
    if not all(math.isfinite(x) for m in w.values() for r in m for x in r): raise ValueError("nonfinite weight")
    tool=sha((ROOT/"atk-kernel/lean-toolchain").read_bytes())
    manifest=sha((ROOT/"atk-kernel/lake-manifest.json").read_bytes())
    changed=0
    for src in model["sources"]:
        if stopped(): break
        p=(ROOT/src["path"]).resolve()
        if p.parent!=U: raise ValueError("source outside allowlist")
        raw=p.read_bytes(); obj=json.loads(raw)
        if not isinstance(obj,dict): raise ValueError("invalid schema")
        key=sha(json.dumps([1,src["path"],sha(raw),sha(modelraw),tool,manifest,sha(Path(__file__).read_bytes())],separators=(",",":")).encode())
        if db.execute("SELECT 1 FROM snapshots WHERE key=?",(key,)).fetchone():
            emit("CACHE_HIT",key=key,source=src["path"]); continue
        rows=[]
        for k,v in obj.items():
            for i,r in enumerate(v if isinstance(v,list) else [v]):
                if stopped(): return
                z,e=project(feature(r),w); rows.append((key,k+"/"+str(i),json.dumps(z),e))
        err=sum(r[3] for r in rows)/max(1,len(rows))
        prev=db.execute("SELECT key FROM snapshots WHERE source=? AND model_sha256=? ORDER BY rowid DESC LIMIT 1",(src["path"],sha(modelraw))).fetchone()
        old={k:json.loads(z) for k,z in db.execute("SELECT record_id,latent FROM embeddings WHERE key=?",prev)} if prev else {}
        distances=[sum((a-b)**2 for a,b in zip(json.loads(z),old[k])) for _,k,z,_ in rows if k in old]
        drift=math.sqrt(sum(distances)/len(distances)) if distances else None
        metrics={"manifest_sha256":manifest,"reconstruction_error":err,"records":len(rows),"drift":drift,"drift_matched_records":len(distances),"formal_verdict":"NOT_EVALUATED","quarantine":err>model["loss_after"][1]}
        with db:
            db.execute("INSERT INTO snapshots(key,source,input_sha256,model_sha256,schema_version,toolchain_hash,metrics) VALUES(?,?,?,?,?,?,?)",(key,src["path"],sha(raw),sha(modelraw),1,tool,json.dumps(metrics)))
            db.executemany("INSERT INTO embeddings VALUES(?,?,?,?)",rows)
        changed+=1
        emit("INDEXED",source=src["path"],key=key,input_sha256=sha(raw),committed=True,**metrics)
    emit("DELTA",changed=changed)
try:
    for _ in range(60):
        if stopped(): break
        try:
            signal.alarm(30)
            cycle()
        except CycleTimeout as e:
            emit("TIMEOUT",reason=str(e)); raise SystemExit(3)
        except (OSError,sqlite3.Error) as e:
            emit("INFRA_FAULT",reason=str(e)); raise SystemExit(2)
        except (ValueError,KeyError,TypeError) as e:
            emit("QUARANTINE",reason=str(e)); raise SystemExit(4)
        finally: signal.alarm(0)
        if os.getenv("RUN_ONCE")=="1": break
        for _ in range(60):
            if stopped(): break
            time.sleep(1)
finally:
    db.close()
    emit("STOPPED")
