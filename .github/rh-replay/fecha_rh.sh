#!/usr/bin/env bash
# Tenta instalar o portao terminal de RH num clone local. NAO faz commit nem push.
# Requer: git, elan, python3. Resultado valido somente pelos logs de uma execucao.
set -euo pipefail
MCORE=e42882f4c9e027cb47f8c00395e59f7dba70545b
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

mkdir -p ../logs-rh
lake update            2>&1 | tee ../logs-rh/1-update.log
lake exe cache get     2>&1 | tee ../logs-rh/2-cache.log
lake build ATK Main    2>&1 | tee ../logs-rh/3-build.log
python3 scripts/instalar_portao.py RH 2>&1 | tee ../logs-rh/4-portao.log
lake build ATK         2>&1 | tee ../logs-rh/5-build-final.log
python3 scripts/universal_green.py 2>&1 | tee ../logs-rh/6-universal.log || true
sha256sum ATK/Terminal/RH.lean lakefile.toml lake-manifest.json ../logs-rh/*.log | tee ../logs-rh/SHA256SUMS
