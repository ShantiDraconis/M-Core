"""Validate a closed, explicit dependency graph for external evidence intake."""
import argparse
import json
from pathlib import Path

def audit(records):
    graph = {}
    for r in records:
        key = r["gap_id"]
        if not isinstance(key, str) or not key or key in graph:
            raise ValueError("Invalid or duplicate node: "+str(key))
        deps = r["dependencies"]
        if not isinstance(deps, list) or any(not isinstance(d,str) for d in deps):
            raise ValueError("Invalid dependencies: "+key)
        graph[key] = deps
    missing = sorted({d for ds in graph.values() for d in ds if d not in graph})
    if missing:
        raise ValueError("Unresolved dependencies: "+", ".join(missing))
    active, done, order = set(), set(), []
    def visit(k):
        if k in active:
            raise ValueError("Dependency cycle at "+k)
        if k in done:
            return
        active.add(k)
        for d in graph[k]:
            visit(d)
        active.remove(k)
        done.add(k)
        order.append(k)
    for k in sorted(graph):
        visit(k)
    return {"state":"DECLARED_GRAPH_ACYCLIC","order":order,"terminal_certified":False,
            "limitation":"Declared dependencies only; Lean proof dependencies must be independently extracted."}

if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("records",type=Path)
    a=p.parse_args()
    print(json.dumps(audit(json.loads(a.records.read_text())),indent=2))
