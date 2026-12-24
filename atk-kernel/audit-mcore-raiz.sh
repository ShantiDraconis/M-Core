#!/bin/bash
# Compila no kernel (Lean do lean-toolchain da raiz, Mathlib do lakefile.lean) os alvos do projeto raiz pedidos em
# MCORE_ALVOS e roda `lake env lean` nos arquivos de MCORE_ARQUIVOS (para os #print axioms). Cache no volume /data.
# Uso no mcore-lean-audit: bash /src/atk-kernel/audit-mcore-raiz.sh
# A imagem só traz atk-kernel/; a raiz (lakefile.lean, lean-toolchain, lean/) vem do mesmo commit, por git.
set -uo pipefail
SHA="${RAILWAY_GIT_COMMIT_SHA:?sem commit}"
SRC="/data/lean-raiz/src"; mkdir -p "$SRC"; cd "$SRC"
[ -d .git ] || git init -q
git fetch -q --depth 1 https://github.com/ShantiDraconis/M-Core "$SHA" && git checkout -q -f FETCH_HEAD || { echo "FETCH_FALHOU $SHA"; exit 1; }
ALVOS="${MCORE_ALVOS:-MCore.FinalFail.RecoveredClosedFragments MCore.FinalFail.GlobalClosedScope}"
ARQS="${MCORE_ARQUIVOS:-lean/MCore/FinalFail/RecoveredClosedFragments.lean lean/MCore/FinalFail/GlobalClosedScope.lean}"
key=$(cat lean-toolchain lakefile.lean | sha256sum | cut -d' ' -f1)
root="/data/lean-raiz/$key"; mkdir -p "$root/lake" "$root/cache"
exec 9>"$root/lock"; flock -n 9 || { echo CACHE_LOCKED; exit 1; }
[ -L .lake ] || { rm -rf .lake; ln -s "$root/lake" .lake; }
export XDG_CACHE_HOME="$root/cache"
echo "INICIO_RAIZ $(date -u +%FT%TZ) commit=${RAILWAY_GIT_COMMIT_SHA:-desconhecido} toolchain=$(cat lean-toolchain)"
( while sleep 120; do echo "HEARTBEAT $(date -u +%FT%TZ)"; done ) & hb=$!
t0=$(date +%s)
lake --version 2>&1 | head -2
if grep -q '"packages":\s*\[\]' lake-manifest.json || [ ! -d .lake/packages/mathlib ]; then
  echo "LAKE_UPDATE $(date -u +%FT%TZ)"; timeout 2400 lake update 2>&1 | tail -5
fi
[ -f "$root/lake/.cache_ok" ] || { timeout 1800 lake exe cache get 2>&1 | tail -3 && touch "$root/lake/.cache_ok"; }
echo "MANIFESTO $(base64 -w0 lake-manifest.json)"
lake build $ALVOS > "$root/build.log" 2>&1; rc=$?
echo "BUILD_RAIZ rc=$rc segundos=$(( $(date +%s) - t0 ))"
grep -E "^(error|✖)|: error" "$root/build.log" | head -80
grep -cE "^✔|Built " "$root/build.log" | sed 's/^/MODULOS_OK /'
for f in $ARQS; do
  echo "=== $f"; lake env lean "$f" 2>&1 | grep -E "axioms|error" | head -40
done
kill $hb 2>/dev/null
echo "FIM_RAIZ $(date -u +%FT%TZ) segundos=$(( $(date +%s) - t0 ))"
