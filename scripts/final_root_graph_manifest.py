"""Read-only graph source manifest; does not infer verified proof edges."""
import json
from pathlib import Path

def discover(root):
    docs = root / "docs"
    index = json.loads((docs / "FINAL_ROOT_RECOVERY_INDEX.json").read_text())
    prefixes = ("proof_relations", "bridge_dependency_graph", "declaration_catalog", "proof_text", "proof_structure", "logical_signature", "certificate_sources", "terminal_dependencies", "harappan")
    sources = []
    def visit(key, value):
        if isinstance(value, dict):
            if isinstance(value.get("path"), str):
                path = (docs / value["path"]).resolve()
                sources.append({"index_key":key,"path":value["path"],"commit":value.get("commit"),"available":path.is_relative_to(root.resolve()) and path.is_file(),"status":"unverified_source"})
            for k,v in value.items():
                if isinstance(v,(dict,list)):
                    visit(key+"."+k,v)
        elif isinstance(value,list):
            for i,v in enumerate(value):
                visit(key+"."+str(i),v)
    for key,value in index.items():
        if key.startswith(prefixes):
            visit(key,value)
    return {"sources":sources,"source_count":len(sources),"verified_edges":None,"complete":False,"FINAL_ROOT":None}
if __name__ == "__main__":
    print(json.dumps(discover(Path(__file__).resolve().parents[1]),ensure_ascii=False,indent=2))
