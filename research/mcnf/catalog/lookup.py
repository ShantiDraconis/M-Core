"""Retrieve a behavior and its parameter record."""
import json
import sys
from pathlib import Path
root = Path(__file__).resolve().parent
entries = json.loads((root/"registry.json").read_text(encoding="utf-8"))["entries"]
def normalize(s):
    return s.strip().replace("⁺","^+").replace("⁻","^-").casefold()
def lookup(expression):
    for entry in entries:
        if normalize(entry["expr"]) == normalize(expression):
            return root/entry["file"]
    raise KeyError(expression)
if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: lookup.py EXPRESSION")
    try:
        p=lookup(sys.argv[1])
        print(p.read_text(encoding="utf-8"))
        print("\n--- parameter determination ---\n")
        print((root/"parameters"/p.with_suffix(".json").name).read_text(encoding="utf-8"))
    except KeyError:
        raise SystemExit("Expression not registered; no behavior inferred")
