"""Lexical discovery only: not Lean elaboration or proof verification."""
import argparse
import hashlib
import json
import re
from pathlib import Path

DECL = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(theorem|lemma|def|axiom|opaque|structure|class|inductive|abbrev)\s+([^\s(:{]+)", re.M)
IMPORT = re.compile(r"^\s*import\s+([^\n]+)", re.M)

def extract(root):
    for path in sorted(root.rglob("*.lean")):
        if any(part in (".git", ".lake") for part in path.relative_to(root).parts):
            continue
        raw = path.read_bytes()
        source = raw.decode("utf-8", errors="replace")
        imports = [m.group(1).strip() for m in IMPORT.finditer(source)]
        matches = list(DECL.finditer(source))
        for i, m in enumerate(matches):
            end = matches[i+1].start() if i+1 < len(matches) else len(source)
            yield {"path": str(path.relative_to(root)), "content_sha256": hashlib.sha256(raw).hexdigest(), "line": source.count("\n", 0, m.start())+1, "kind": m.group(1), "name_lexical": m.group(2), "source_fragment": source[m.start():end], "module_imports_lexical": imports, "status": "DISCOVERED_UNVERIFIED"}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w", encoding="utf-8") as out:
        for record in extract(args.root):
            out.write(json.dumps(record, ensure_ascii=False)+"\n")
