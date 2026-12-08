"""Lookup a catalog expression; no evaluation or certification is implied."""
import json
import sys
from pathlib import Path
root = Path(__file__).resolve().parent
entries = json.loads((root / "registry.json").read_text(encoding="utf-8"))["entries"]
def normalize(s):
    return s.strip().replace("⁺", "^+").replace("⁻", "^-").casefold()
def lookup(expression):
    key = normalize(expression)
    for entry in entries:
        if normalize(entry["expr"]) == key:
            return root / entry["file"]
    raise KeyError(expression)
if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: lookup.py EXPRESSION")
    try:
        print(lookup(sys.argv[1]).read_text(encoding="utf-8"))
    except KeyError:
        raise SystemExit("Expression not registered; no behavior inferred")
