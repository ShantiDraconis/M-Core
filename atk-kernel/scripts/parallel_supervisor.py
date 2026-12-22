import os, sys, subprocess, threading, time, json, hashlib
from pathlib import Path
cpus=sorted(os.sched_getaffinity(0))
if len(cpus)<8:
    raise SystemExit("Eight logical CPUs required for strict 6+1+1 allocation")
out=Path("audit-build")
out.mkdir(exist_ok=True)
stop=threading.Event()
errors=[]
def monitor(cpu, name, fn):
    try:
        os.sched_setaffinity(0,{cpu})
        while not stop.is_set():
            fn()
            stop.wait(5)
        fn()
    except Exception as e:
        errors.append(str(e))
def evidence():
    p=out/"route-ledger.json"
    data=p.read_bytes()
    json.loads(data)
    (out/"route-ledger.sha256").write_text(hashlib.sha256(data).hexdigest()+"\n")
def audit():
    p=out/"parallel-build.log"
    if p.exists():
        data=p.read_bytes()
        (out/"live-audit.json").write_text(json.dumps({"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"sorryAx_mentions":data.count(b"sorryAx"),"terminal_certification":"NOT_ESTABLISHED"}))
threads=[threading.Thread(target=monitor,args=(cpus[6],"evidence",evidence)),threading.Thread(target=monitor,args=(cpus[7],"audit",audit))]
for t in threads:t.start()
try:
    print("CPU allocation",cpus[:6],cpus[6],cpus[7],flush=True)
    rc=subprocess.call(["taskset","-c",",".join(map(str,cpus[:6])),"lake","build",*sys.argv[1:]])
finally:
    stop.set()
    for t in threads:t.join()
if errors: print(errors,file=sys.stderr)
sys.exit(rc or int(bool(errors)))
