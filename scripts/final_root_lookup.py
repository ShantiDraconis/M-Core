"""Build/query a local lexical index of recovered records. Python 3 + SQLite FTS5."""
import argparse
import json
import sqlite3
from pathlib import Path

def build(root, db):
    docs = root / "docs"
    idx = json.loads((docs / "FINAL_ROOT_RECOVERY_INDEX.json").read_text())
    with sqlite3.connect(db) as conn:
        conn.execute("CREATE VIRTUAL TABLE IF NOT EXISTS records USING fts5(kind, origin, body)")
        conn.execute("DELETE FROM records")
        for batch in idx["batches"]:
            path = docs / batch["path"]
            for record in json.loads(path.read_text()):
                for branch in record["branches"]:
                    conn.execute("INSERT INTO records VALUES (?,?,?)", ("branch", record["repo"], json.dumps(branch, ensure_ascii=False)))
        for key in ("proof_candidates",):
            path = docs / idx[key]
            data = json.loads(path.read_text())
            def walk(obj):
                if isinstance(obj, list):
                    for item in obj:
                        yield from walk(item)
                elif isinstance(obj, dict):
                    if "url" in obj or "display_url" in obj:
                        yield obj
                    else:
                        for value in obj.values():
                            yield from walk(value)
            for record in walk(data):
                conn.execute("INSERT INTO records VALUES (?,?,?)", ("candidate_unverified", str(record.get("url", record.get("display_url", ""))), json.dumps(record, ensure_ascii=False)))
        for name in ("FINAL_ROOT_HISTORICAL_CONSOLIDATION_20261211.md", "FINAL_ROOT_INTERNAL_SOURCE_BUNDLE_20261211.json", "FINAL_ROOT_LOOKUP_PROTOCOL.md"):
            path = docs / name
            if path.exists():
                conn.execute("INSERT INTO records VALUES (?,?,?)", ("historical_source", name, path.read_text()))
        print(conn.execute("SELECT kind, count(*) FROM records GROUP BY kind").fetchall())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--db", default="final_root_lookup.sqlite")
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--query")
    args = parser.parse_args()
    if args.build:
        build(args.root, args.db)
    if args.query:
        with sqlite3.connect(args.db) as conn:
            for row in conn.execute("SELECT kind, origin, snippet(records,2,'[',']','...',40) FROM records WHERE records MATCH ? ORDER BY rank LIMIT 50", (args.query,)):
                print(json.dumps(row, ensure_ascii=False))

if __name__ == "__main__":
    main()
