"""Lexical candidate catalog; never grants mathematical proof credit."""
import argparse
import hashlib
import json
import sqlite3
from pathlib import Path
import unicodedata
import re

def normalize(s):
    return " ".join(re.findall(r"\w+", unicodedata.normalize("NFKD", s.casefold()).encode("ascii", "ignore").decode()))

def walk(obj, pointer=""):
    if isinstance(obj, dict):
        for k, v in obj.items():
            yield from walk(v, pointer + "/" + str(k).replace("~","~0").replace("/","~1"))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk(v, pointer + "/" + str(i))
    elif isinstance(obj, str):
        yield pointer, obj

def build(root, db):
    docs = root / "docs"
    taxonomy = json.loads((docs / "FINAL_ROOT_TAXONOMY_175.json").read_text())["categories"]
    alias_path = docs / "FINAL_ROOT_TAXONOMY_ALIASES.json"
    aliases = {r["id"]: r["aliases"] for r in json.loads(alias_path.read_text())["records"]} if alias_path.exists() else {}
    terms = {c["id"]: {normalize(x) for x in [c["name"], *aliases.get(c["id"], [])]} for c in taxonomy}
    index = json.loads((docs / "FINAL_ROOT_RECOVERY_INDEX.json").read_text())
    paths = {"FINAL_ROOT_RECOVERY_INDEX.json", "SHANTIDRACONIS_GLOBAL_COORDINATION.json"}
    for _, value in walk(index):
        if value.endswith((".json", ".md")):
            paths.add(value)
    missing = []
    with sqlite3.connect(db) as conn:
        conn.execute("CREATE TABLE IF NOT EXISTS catalog(category TEXT, source TEXT, pointer TEXT, digest TEXT, body TEXT, status TEXT, PRIMARY KEY(category,source,pointer,digest))")
        conn.execute("DELETE FROM catalog")
        for name in sorted(paths):
            p = (root / name if name.startswith(("docs/","scripts/")) else docs / name).resolve()
            if not p.is_relative_to(root.resolve()) or not p.is_file():
                missing.append(name)
                continue
            raw = p.read_text()
            records = walk(json.loads(raw)) if p.suffix == ".json" else enumerate(raw.splitlines())
            for pointer, body in records:
                normalized = " " + normalize(body) + " "
                digest = hashlib.sha256(body.encode()).hexdigest()
                for cat in taxonomy:
                    if any(term and " " + term + " " in normalized for term in terms[cat["id"]]):
                        conn.execute("INSERT OR IGNORE INTO catalog VALUES (?,?,?,?,?,?)",(cat["id"],str(p.relative_to(root)),str(pointer),digest,body,"lexical_candidate_unverified"))
        counts = dict(conn.execute("SELECT category,count(*) FROM catalog GROUP BY category"))
    return {"categories":len(taxonomy),"counts":{c["id"]:counts.get(c["id"],0) for c in taxonomy},"missing_paths":missing,"complete":False,"FINAL_ROOT":None}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument("--db",default="final_root_catalog.sqlite")
    p.add_argument("--build",action="store_true")
    p.add_argument("--category")
    a = p.parse_args()
    if a.build:
        print(json.dumps(build(a.root.resolve(),a.db),ensure_ascii=False))
    if a.category:
        with sqlite3.connect(a.db) as conn:
            for row in conn.execute("SELECT source,pointer,digest,body,status FROM catalog WHERE category=? LIMIT 100",(a.category,)):
                print(json.dumps(row,ensure_ascii=False))
if __name__ == "__main__":
    main()
