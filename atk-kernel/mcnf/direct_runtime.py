import argparse, hashlib, itertools, pathlib, sqlite3, subprocess, tempfile, re, os
p=argparse.ArgumentParser()
p.add_argument("--goal",required=True)
p.add_argument("--module",action="append",default=[])
p.add_argument("--budget",type=int,default=24)
p.add_argument("--db",required=True)
a=p.parse_args()
pathlib.Path(a.db).parent.mkdir(parents=True,exist_ok=True)
db=sqlite3.connect(a.db,timeout=30)
db.execute("pragma journal_mode=WAL")
db.execute("create table if not exists direct_attempts (id text primary key, source text, status text, log text)")
fp=os.environ.get("RAILWAY_GIT_COMMIT_SHA") or subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()
allowed={"propext","Classical.choice","Quot.sound"}
count=0
for n in range(3):
 for prefix in itertools.product(("intro","constructor","symm"),repeat=n):
  for tactic in ("assumption","rfl","exact?","omega","linarith","aesop","solve_by_elim","simp_all"):
   for goal in (a.goal,"¬ ("+a.goal+")"):
    src="".join("import "+m+"\n" for m in a.module)+"\nset_option warningAsError true\nset_option maxHeartbeats 200000 in\ntheorem candidate : "+goal+" := by\n  "+" <;> ".join((*prefix,tactic))+"\n#print axioms candidate\n"
    key=hashlib.sha256((fp+"\0"+src).encode()).hexdigest()
    if db.execute("select 1 from direct_attempts where id=? and status not in ('TIMEOUT','BLOCKED')",(key,)).fetchone(): continue
    with tempfile.TemporaryDirectory() as d:
     f=pathlib.Path(d)/"Candidate.lean"; f.write_text(src)
     try:
      r=subprocess.run(["lake","env","lean",str(f)],capture_output=True,text=True,timeout=120)
      log=r.stdout+r.stderr
      m=re.search(r"'candidate' depends on axioms: \[([^\]]*)\]",log)
      audit=("'candidate' does not depend on any axioms" in log or (m and set(x.strip() for x in m[1].split(",") if x.strip())<=allowed)) and "sorryAx" not in log
      status="KERNEL_AXIOMS_PASS" if r.returncode==0 and audit else "REJECTED" if r.returncode else "AUDIT_REQUIRED"
     except subprocess.TimeoutExpired: status,log="TIMEOUT","timeout"
     except OSError as e: status,log="BLOCKED",str(e)
    with db: db.execute("insert or replace into direct_attempts values (?,?,?,?)",(key,src,status,log))
    print(key,status,flush=True)
    count+=1
    if status=="BLOCKED": raise SystemExit(2)
    if status=="KERNEL_AXIOMS_PASS" or count>=a.budget: raise SystemExit(0)
