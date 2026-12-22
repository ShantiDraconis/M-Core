import json, shutil, pathlib, sys
root = pathlib.Path(__file__).resolve().parent
registry = json.loads((root / "runtime-registry.json").read_text())
report = {name: shutil.which(name) for name in registry["groups"]["core"]}
print(json.dumps(report, indent=2))
sys.exit(0 if all(report[x] for x in ["git","gh","python3","elan","lake","lean"]) else 2)
