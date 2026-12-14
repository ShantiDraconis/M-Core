import pathlib, json, subprocess, hashlib
ROOT = pathlib.Path(__file__).resolve().parent.parent
def main():
    records = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or p.is_symlink() or any(x in {".git",".lake",".venv","state"} for x in p.parts): continue
        if p.suffix.lower() not in {".tex",".bib",".md",".pdf",".rst"}: continue
        records.append({"path":str(p.relative_to(ROOT)),"sha256":hashlib.sha256(p.read_bytes()).hexdigest(),"kind":p.suffix,"status":"DISCOVERED"})
    out=ROOT/"universal"/"state"
    out.mkdir(exist_ok=True)
    (out/"publication-index.json").write_text(json.dumps(records,indent=2))
    print(json.dumps({"documents":len(records),"status":"INDEXED_NOT_REVISED"}))
if __name__=="__main__": main()
