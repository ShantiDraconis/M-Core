#!/usr/bin/env bash
# Targeted RH compilation. No automatic status promotion, package updates, or commits.
set -Eeuo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
LOG_DIR="${RH_LOG_DIR:-$(pwd)/.rh-compact-audit}"
mkdir -p "$LOG_DIR"
LOG_DIR="$(cd "$LOG_DIR" && pwd)"
exec > >(tee "$LOG_DIR/run.log") 2>&1
trap 'rc=$?; printf "exit_code=%s\n" "$rc" > "$LOG_DIR/exit-status.txt"; exit "$rc"' EXIT
rm -f "$LOG_DIR/axioms.log" "$LOG_DIR/result.txt"
printf 'started_utc=%s\n' "$(date -u +%FT%TZ)"
git rev-parse HEAD | tee "$LOG_DIR/commit.txt"
command -v lean
command -v lake
lean --version | tee "$LOG_DIR/lean-version.txt"
lake --version
python3 - <<'PY'
import json, pathlib, tomllib
root = pathlib.Path(".")
assert root.joinpath("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
cfg = tomllib.loads(root.joinpath("lakefile.toml").read_text())
manifest = json.loads(root.joinpath("lake-manifest.json").read_text())
pins = {"GRH": ("72fead102f663d5c7a407964a13dc0cf9d977207", "grh-compact"), "mathlib": ("56a005855ea17e0b0958f73ec801ae140b0a1679", None)}
for name, (rev, subdir) in pins.items():
    x = next(p for p in cfg["require"] if p["name"] == name)
    y = next(p for p in manifest["packages"] if p["name"] == name)
    assert x["rev"] == y["rev"] == rev
    assert x.get("subDir") == y.get("subDir") == subdir
print("Pinned dependency preflight: PASS")
PY
git diff --quiet -- lean-toolchain lakefile.toml lake-manifest.json
lake exe cache get
git diff --quiet -- lean-toolchain lakefile.toml lake-manifest.json
lake build ATK.Terminal.RH
lake env lean ATK/Terminal/RH.lean | tee "$LOG_DIR/axioms.log"
python3 - "$LOG_DIR/axioms.log" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
allow = {"propext", "Classical.choice", "Quot.sound"}
for name in ("ATK.Terminal.RH.produtor", "ATK.Terminal.RH.terminal"):
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if not m:
        if f"'{name}' does not depend on any axioms" in text:
            continue
        raise SystemExit(f"Missing axioms output: {name}")
    axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    if not axioms <= allow:
        raise SystemExit(f"Unexpected axioms for {name}: {axioms - allow}")
print("Terminal axiom allowlist: PASS")
PY
git diff --quiet -- lean-toolchain lakefile.toml lake-manifest.json
if [[ "${RH_FULL_BUILD:-0}" == 1 ]]; then
  lake build
  lake build ATK.HerancaRH
fi
printf '%s\n' 'TARGET_BUILD_AND_AXIOM_CHECK_PASSED; INDEPENDENT_TERMINAL_AUDIT_REQUIRED; NO_CERTIFICATE_ISSUED' | tee "$LOG_DIR/result.txt"
