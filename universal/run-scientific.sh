#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p state
exec > >(tee state/scientific-build.log) 2>&1
python3 publications.py
python3 -m compileall -q -x '/(\.venv|\.lake)/' .
lake --version
lean --version
lake update
lake build
lake exe shantidraconis validate-index
python3 - <<'PY'
import json,pathlib
m=json.loads(pathlib.Path("UNIVERSAL_MASTER_INDEX.json").read_text())
lines=[]
for module,record in m["formal_modules"].items():
    lines.append("import "+module)
lines.append("-- Axiom audit requires qualified declaration names.")
pathlib.Path("state/AxiomImports.lean").write_text("\n".join(lines)+"\n")
PY
lake env lean state/AxiomImports.lean
printf 'BUILD_AND_IMPORT_PASS; AXIOM_CLOSURE_NOT_CERTIFIED\n'

python3 audit-axioms.py
printf 'INDEXED_AXIOM_AUDIT_PASS; GLOBAL_CERTIFICATION_NOT_ESTABLISHED\n'

python3 compile-publications.py
