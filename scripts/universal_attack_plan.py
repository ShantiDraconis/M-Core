"""Enumerate reciprocal attack candidates lazily; never certify mathematical claims."""
import json
import sys
from itertools import product

def candidates(nodes):
    seen = set()
    for node in nodes:
        key = node["id"]
        if key in seen:
            raise ValueError("duplicate node id: " + key)
        seen.add(key)
    for a, b in product(nodes, repeat=2):
        yield {"source": a["id"], "target": b["id"],
               "self_attack": a["id"] == b["id"],
               "status": "REQUIRES_PROVED_TRANSPORT",
               "terminal_verified": False}

if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as f:
        nodes = json.load(f)
    for edge in candidates(nodes):
        print(json.dumps(edge, ensure_ascii=False))
