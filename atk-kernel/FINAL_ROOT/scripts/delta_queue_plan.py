"""Offline delta queue planner. Never deploys or merges."""
import hashlib, json, sys
from pathlib import Path

def plan(queue, checkpoint):
    if checkpoint.get("deployment") != queue["activeDeployment"]:
        raise ValueError("deployment mismatch")
    if checkpoint.get("sha") != queue["activeSHA"]:
        raise ValueError("snapshot mismatch")
    if checkpoint.get("state") != "SAFE_CHECKPOINT":
        return {"state":"WAIT","ready":[]}
    done=set(checkpoint.get("completed_hashes", []))
    ready=[]
    seen=set()
    for task in queue["tasks"]:
        if task["state"] != "QUEUED":
            continue
        digest=hashlib.sha256(json.dumps(task,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        if digest not in done and digest not in seen:
            ready.append({"hash":digest,"task":task})
            seen.add(digest)
    return {"state":"PLAN_ONLY","ready":ready}

if __name__=="__main__":
    print(json.dumps(plan(json.loads(Path(sys.argv[1]).read_text()),json.loads(Path(sys.argv[2]).read_text())),indent=2))
