import argparse, json, pathlib, subprocess, hashlib, os
ROOT = pathlib.Path(__file__).resolve().parent
OUT = ROOT / "state"
OUT.mkdir(exist_ok=True)
CATEGORIES = "Repositories Branches History Indices MCore MathLib Sets NumericSets NumericClasses NullClasses ZeroClasses InfinityClasses Operators Operations Semantics Axioms Laws Bounds Limits Derivatives Integrals LHopital Transformations Generators Conductors Transports Bridges Connectors Witnesses Theorems Lemmas Proofs Evidence Obligations Agents Engines UMMI Millennium Beal Audit Certificates Recovery FinalRoot".split()
POLICY = json.loads((ROOT / "proof-production-policy.json").read_text())
MASTER = json.loads((ROOT / "UNIVERSAL_MASTER_INDEX.json").read_text())
CATEGORIES = sorted(set(CATEGORIES + POLICY["additional_categories"] + [item["name"] for group in MASTER["groups"].values() for item in group]))
def run(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True)
def save(name, data):
    p = OUT / name
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2))
    tmp.replace(p)
def discover():
    pages = json.loads(run("gh", "api", "--paginate", "--slurp", "/user/repos?per_page=100&affiliation=owner"))
    repos = [r for page in pages for r in page if r["owner"]["login"].lower()=="shantidraconis"]
    inventory = []
    for r in repos:
        branches = json.loads(run("gh","api","--paginate","--slurp",f"/repos/{r['full_name']}/branches?per_page=100"))
        inventory.append({"repo":r["full_name"],"branches":[{"name":b["name"],"sha":b["commit"]["sha"]} for page in branches for b in page]})
        save("inventory.partial.json",inventory)
    save("inventory.json",inventory)
    return inventory
def index():
    source = ROOT.parent / "docs" / "FINAL_ROOT_RECOVERY_INDEX.json"
    historical = json.loads(source.read_text())
    save("historical-index.json",{"sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"data":historical})
    records=[]
    for p in ROOT.parent.rglob("*"):
        if not p.is_file() or any(x in {".git",".lake","state"} for x in p.parts): continue
        if p.is_symlink(): continue
        data=p.read_bytes()
        records.append({"path":str(p.relative_to(ROOT.parent)),"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data),"classification":"UNREVIEWED","suffix":p.suffix})
    save("local-index.json",records)
    return records
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("command",choices=["discover","recover","index","agents","reconcile","prove","audit","certify","final-root","universal","think","quantum","superintelligence","rosetta","validate-index"])
    parser.add_argument("--all",action="store_true")
    args=parser.parse_args()
    if args.command in {"quantum","superintelligence"}:
        from sqci import main as sqci_main
        report = sqci_main()
        save("sqci.json",report)
        print(json.dumps(report,indent=2))
        return 0 if args.command == "quantum" else 2
    if args.command == "validate-index":
        missing = [p for p in MASTER["existing_registries"] if not (ROOT / p).is_file()]
        for p in MASTER["existing_registries"]:
            if (ROOT / p).is_file(): json.loads((ROOT / p).read_text())
        modules = MASTER["formal_modules"]
        missing += [v["path"] for v in modules.values() if not (ROOT / v["path"]).is_file()]
        root = (ROOT / "ShantiDraconis.lean").read_text().splitlines()
        missing_imports = [n for n in modules if n != "ShantiDraconis" and "import "+n not in root]
        report = {"modules":len(modules),"theorems":sum(len(v["theorems"]) for v in modules.values()),"missing":missing,"missing_imports":missing_imports,"kernel":"NOT_RUN"}
        save("index-validation.json",report)
        print(json.dumps(report,indent=2))
        return 2 if missing or missing_imports else 0
    if args.command == "rosetta":
        from rosetta import selftest
        report = selftest()
        save("rosetta.json",report)
        print(json.dumps(report,indent=2))
        return 0
    if args.command == "think":
        from cognitive import decide
        print(json.dumps(decide(), indent=2))
        return 0
    if args.command in {"discover","universal"}: discover()
    if args.command in {"recover","index","universal"}: index()
    report={"categories":{c:"PENDING" for c in CATEGORIES},"proof_policy":POLICY,"master_index":MASTER,"global_certification":"NOT_VERIFIED","final_root":"NOT_VERIFIED","blockers":["Remote source recovery and per-toolchain builds not implemented","Agent execution and transitive axiom audit not implemented","Mathematical obligations not established"]}
    save("audit.json",report)
    print(json.dumps(report,indent=2))
    return 0 if args.command in {"discover","recover","index"} else 2
if __name__=="__main__": raise SystemExit(main())
