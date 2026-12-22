import json, subprocess, sys
from pathlib import Path

BASE="2e43209371b6c345d28b5dcabf4953bbb2cff104"
MCORE="f192c76808ae71a59730f31269fcb4c90b4951e8"
ALLOWED_PREFIX="certification/2026-09-18/"
ALLOWED_WORKFLOW=".github/workflows/third-temple-certification.yml"

def run(*args):
    return subprocess.check_output(args, text=True).strip()

def fail(msg):
    print("CERT_FAIL:", msg)
    sys.exit(1)

required=[
"certification/2026-09-18/full/CANONICAL_ARCHITECTURE.md",
"certification/2026-09-18/full/EIGHT_GATES.md",
"certification/2026-09-18/full/FIVE_CHAMBERS.md",
"certification/2026-09-18/full/MESSIAH_ROUTE.md",
"certification/2026-09-18/full/HOLY_OF_HOLIES.md",
"certification/2026-09-18/full/EPISTEMIC_FIREWALL.md",
"certification/2026-09-18/full/DMT_ACACIA_BOUNDARY.md",
"certification/2026-09-18/full/MCORE_COMPLETE_LOCK.json",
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
if len(lock.get("recorded_primary_cores",[]))!=7: fail("M-Core primary core list incomplete")

route=Path("certification/2026-09-18/full/MESSIAH_ROUTE.md").read_text()
if "G8" not in route or "C5" not in route or "INNER_SANCTUM" not in route:
    fail("route incomplete")

print("CERT_OK")
print("HEAD="+run("git","rev-parse","HEAD"))
print("BASE="+BASE)
print("MCORE="+MCORE)
