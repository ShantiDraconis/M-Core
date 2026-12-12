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
        concept_path = docs / idx["concept_index"]["path"]
        for concept in json.loads(concept_path.read_text())["concepts"]:
            conn.execute("INSERT INTO records VALUES (?,?,?)", ("concept_unverified", concept["problem"], json.dumps(concept, ensure_ascii=False)))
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
        cert_path = docs / idx["certificate_index"]["path"]
        for query in json.loads(cert_path.read_text())["queries"]:
            for hit in query["hits"]:
                conn.execute("INSERT INTO records VALUES (?,?,?)", ("certificate_candidate_unverified", hit.get("url") or "", json.dumps(hit, ensure_ascii=False)))
        # Direct evidence retrieval from the proof index, preserving provenance.
        for key in ("proof_structure_batches", "logical_signature_batches"):
            for batch in idx.get(key, []):
                path = docs / batch["path"]
                for record in json.loads(path.read_text())["records"]:
                    origin = "{}:{}@{}".format(record.get("path"), record.get("line"), record.get("ref"))
                    conn.execute("INSERT INTO records VALUES (?,?,?)",
                                 (key + "_unverified", origin, json.dumps(record, ensure_ascii=False)))
        for key in ("harappan_full_records",):
            for batch in idx.get(key, {}).get("batches", []):
                path = docs / batch["path"]
                data = json.loads(path.read_text())
                records = data if isinstance(data, list) else data["records"]
                for record in records:
                    conn.execute("INSERT INTO records VALUES (?,?,?)",
                                 ("harappan_empirical_unverified", batch["path"], json.dumps(record, ensure_ascii=False)))
        for name in ("FINAL_ROOT_HISTORICAL_CONSOLIDATION_20261211.md", "FINAL_ROOT_INTERNAL_SOURCE_BUNDLE_20261211.json", "FINAL_ROOT_LOOKUP_PROTOCOL.md"):
            path = docs / name
            if path.exists():
                conn.execute("INSERT INTO records VALUES (?,?,?)", ("historical_source", name, path.read_text()))
        # Index all recent transverse batches and individual declaration fragments.
        for key, entry in idx.items():
            if not key.startswith(("o1_o2_transverse_", "beal_producer_", "beal_family_crosswalk_", "transverse_declarations_")):
                continue
            path = docs / entry["path"]
            content = path.read_text(encoding="utf-8")
            if path.suffix.lower() == ".md":
                conn.execute("INSERT INTO records VALUES (?,?,?)",
                             (key + "_unverified", entry["path"], content))
                continue
            data = json.loads(content)
            records = data.get("records", data.get("rows", [data]))
            for record in records:
                origin = "{}:{}@{}".format(record.get("path", entry["path"]), record.get("line", ""), record.get("sha", ""))
                conn.execute("INSERT INTO records VALUES (?,?,?)",
                             (key + "_unverified", origin, json.dumps(record, ensure_ascii=False)))
        print(conn.execute("SELECT kind, count(*) FROM records GROUP BY kind").fetchall())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--db", default="final_root_lookup.sqlite")
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--query")
    parser.add_argument("--problem", help="Expand a problem into indexed retrieval aliases")
    args = parser.parse_args()
    if args.build:
        build(args.root, args.db)
    if args.problem:
        concepts = json.loads((args.root / "docs" / "FINAL_ROOT_CONCEPT_INDEX.json").read_text())["concepts"]
        match = next((c for c in concepts if c["problem"].casefold() == args.problem.casefold()), None)
        if match is None:
            parser.error("Unknown problem identifier")
        args.query = " OR ".join(chr(34) + x.replace(chr(34), chr(34)*2) + chr(34) for x in match["aliases"])
    if args.query:
        with sqlite3.connect(args.db) as conn:
            for row in conn.execute("SELECT kind, origin, snippet(records,2,'[',']','...',40) FROM records WHERE records MATCH ? ORDER BY rank LIMIT 50", (args.query,)):
                print(json.dumps(row, ensure_ascii=False))

if __name__ == "__main__":
    main()
