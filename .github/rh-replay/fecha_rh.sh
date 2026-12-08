#!/usr/bin/env bash
# Tenta instalar o portao terminal de RH num clone local. NAO faz commit nem push.
# Requer: git, elan, python3; cerca de 12 nucleos e 24 GB.
# Nunca executado com Lean real (testado so o encadeamento, com um `lake` falso).
# Compila apenas a cadeia de RH. Nao e a auditoria completa do kernel.
set -euo pipefail
MCORE=58a00a0302f2ff744153fb7ac2839b3765002171
GRH=72fead102f663d5c7a407964a13dc0cf9d977207
MATHLIB=56a005855ea17e0b0958f73ec801ae140b0a1679
W="${1:-$PWD/mcore-rh}"
[ -e "$W" ] && { echo "ja existe: $W"; exit 1; }

git clone https://github.com/ShantiDraconis/M-Core "$W"
git -C "$W" checkout -q "$MCORE"
cd "$W/atk-kernel"

echo "leanprover/lean4:v4.35.0" > lean-toolchain
cat > lakefile.toml <<TOML
name = "ATK"
defaultTargets = ["ATK"]

[[require]]
name = "GRH"
git = "https://github.com/lsernau/grh-lean"
rev = "$GRH"
subDir = "grh-compact"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$MATHLIB"

[[lean_lib]]
name = "ATK"
TOML

# Opcional: LAKE_CACHE=<pasta> guarda o build fora do clone, para retomar numa proxima execucao.
if [ -n "${LAKE_CACHE:-}" ]; then mkdir -p "$LAKE_CACHE"; rm -rf .lake; ln -s "$LAKE_CACHE" .lake; fi
mkdir -p ATK/Terminal
cat > ATK/Terminal/RH.lean <<'LEAN'
import Main
import ATK.FinalRoot
import ATK.NecessidadeRH

namespace ATK.Terminal.RH

theorem produtor : Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0) :=
  ATK.NecessidadeRH.rh_iff_DN.mp _root_.riemannHypothesis

theorem terminal : RiemannHypothesis := ATK.NecessidadeRH.rh_iff_DN.mpr produtor

end ATK.Terminal.RH

#print axioms ATK.Terminal.RH.produtor
#print axioms ATK.Terminal.RH.terminal
LEAN

mkdir -p ../logs-rh reports
lake update            2>&1 | tee ../logs-rh/1-update.log
lake exe cache get     2>&1 | tee ../logs-rh/2-cache.log
timeout "${BUILD_TIMEOUT:-0}" lake build +Main +ATK.FinalRoot +ATK.NecessidadeRH 2>&1 | tee ../logs-rh/3-build.log
python3 scripts/instalar_portao.py RH 2>&1 | tee ../logs-rh/4-portao.log

# O auditor so aceita o portao com estes dois arquivos (mesmo formato do workflow atk-kernel.yml).
if lake env lean ATK/Terminal/RH.lean > reports/audit_Terminal_RH.log 2>&1; then
  echo "ATK/Terminal/RH.lean OK" > reports/file_status.txt
else
  echo "ATK/Terminal/RH.lean FAIL" > reports/file_status.txt
fi
cat reports/audit_Terminal_RH.log reports/file_status.txt | tee ../logs-rh/5-axiomas.log
python3 scripts/universal_green.py 2>&1 | tee ../logs-rh/6-universal.log
sha256sum ATK/Terminal/RH.lean lakefile.toml lake-manifest.json ../logs-rh/*.log | tee ../logs-rh/SHA256SUMS

python3 - <<'PY'
import json, sys
r = json.load(open("reports/universal_green.json"))
rh = next(l for l in r["lines"] if l["id"] == "RH")
print("LINHA RH:", rh["estado"], rh["gate"]["reason"])
sys.exit(0 if rh["estado"] == "PROVADA" else 1)
PY
