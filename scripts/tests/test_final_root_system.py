import json, os, subprocess, sys, tempfile
from pathlib import Path
root=Path(sys.argv[1])
# Absence of Lean must not yield a successful attestation, even when the index
# and the software-only tests pass.
with tempfile.TemporaryDirectory() as d:
    env=dict(os.environ)
    # Remove any elan shim dir without preventing Python/git/bash from running.
    env["PATH"]=os.pathsep.join(p for p in env["PATH"].split(os.pathsep) if not (Path(p)/"lean").exists())
    r=subprocess.run([sys.executable, str(root/'scripts/final_root_system.py')], cwd=root, env=env, text=True,capture_output=True)
    assert r.returncode == 2, (r.returncode,r.stdout,r.stderr)
    result=json.loads(r.stdout)
    assert result["FINAL_ROOT"] == "PENDING", result
    assert result["scope"] == "mcore.system.v1", result
    assert result["mathematical_claims_certified"] == [], result
    assert result["checks"]["lean_core"]["status"] == "PENDING", result
print("SYSTEM_SCOPE_WITHOUT_LEAN=PASS")
