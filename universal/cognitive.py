"""Deterministic decision bootstrap; not an LLM or proof engine."""
import json, pathlib
ROOT = pathlib.Path(__file__).resolve().parent
STATE = ROOT / "state"
def decide():
    policy = json.loads((ROOT / "cognitive-policy.json").read_text())
    STATE.mkdir(exist_ok=True)
    tasks = [
        ("discover", 100, [], (STATE / "inventory.json").exists()),
        ("index", 90, ["discover"], (STATE / "local-index.json").exists()),
        ("recover_remote", 85, ["discover"], False),
        ("audit_kernel", 80, ["recover_remote","index"], False),
        ("prove", 70, ["audit_kernel"], False)]
    done = {name for name, _, _, complete in tasks if complete}
    ready = [(score,name) for name,score,deps,complete in tasks if not complete and set(deps)<=done]
    decision = {"next":max(ready)[1] if ready else "WAIT", "completed_artifacts":sorted(done), "mode":"recommendation_only","policy":policy["name"]}
    path = STATE / "decisions.json"
    history = json.loads(path.read_text()) if path.exists() else []
    history.append(decision)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(history,indent=2))
    tmp.replace(path)
    return decision
if __name__ == "__main__":
    print(json.dumps(decide(),indent=2))
