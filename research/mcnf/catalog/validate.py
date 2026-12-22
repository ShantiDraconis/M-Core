import csv, json
from pathlib import Path
root=Path(__file__).resolve().parent
reg=json.loads((root/"registry.json").read_text(encoding="utf-8"))
entries=reg["entries"]
assert len({x["id"] for x in entries})==len(entries)
assert len({x["expr"].casefold() for x in entries})==len(entries)
assert all((root/x["file"]).is_file() for x in entries)
with (root/"intersections.csv").open(encoding="utf-8",newline="") as f:
    pairs=list(csv.DictReader(f))
assert len(pairs)==6400 and len({(x["left"],x["right"]) for x in pairs})==6400
print(f"{len(entries)} entries; {len(pairs)} pairs; structural validation passed")
