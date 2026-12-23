import json, subprocess, sys
from pathlib import Path

BASE="26b785587448b9767c422a02bad253820bbe7805"
MCORE="f192c76808ae71a59730f31269fcb4c90b4951e8"
ALLOWED_PREFIX="certification/2026-09-18/"
ALLOWED_WORKFLOW=".github/workflows/elyon-certification.yml"

def run(*args):
    return subprocess.check_output(args,text=True).strip()

def fail(msg):
    print("CERT_FAIL:",msg)
    sys.exit(1)

required=[
"certification/2026-09-18/full/ELYON_INTERFACE.md",
"certification/2026-09-18/full/CLOSED_GATE_STATE.md",
"certification/2026-09-18/full/MCORE_COMPLETE_LOCK.json",
"certification/2026-09-18/full/SAFETY_FIREWALL.md",
"certification/2026-09-18/full/TRANSITION_REQUIREMENTS.md",
"certification/2026-09-18/full/CERTIFICATION_REQUIREMENTS.md",
]
for p in required:
    if not Path(p).is_file(): fail("missing "+p)

diff=run("git","diff","--name-status",BASE+"..HEAD")
for line in diff.splitlines():
    if not line: continue
    status,path=line.split("\t",1)
    if status!="A": fail("historical file changed: "+line)
    if not (path.startswith(ALLOWED_PREFIX) or path==ALLOWED_WORKFLOW):
        fail("addition outside certified namespace: "+path)

lock=json.loads(Path("certification/2026-09-18/full/MCORE_COMPLETE_LOCK.json").read_text())
if lock.get("sha")!=MCORE: fail("M-Core SHA mismatch")

state=Path("certification/2026-09-18/full/CLOSED_GATE_STATE.md").read_text()
if "ELYON_PORTAL = SEALED_CLOSED" not in state: fail("Elyon not sealed closed")

print("CERT_OK")
print("HEAD="+run("git","rev-parse","HEAD"))
print("BASE="+BASE)
print("MCORE="+MCORE)
