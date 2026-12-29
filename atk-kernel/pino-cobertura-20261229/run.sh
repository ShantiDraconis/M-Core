#!/usr/bin/env bash
# Cobertura 29/12: os 119 módulos sem evidência de kernel (registro/DELTA_COBERTURA_20261229.json), fora da
# rodada 6fab6db do gate. Mesmo pino da main (Lean 4.35.0, Mathlib 56a0058), cache persistente de /data.
# Rodada paga autorizada pelo titular em 2026-12-29 08:29. Teto pelo estimador do delta_lotes.py.
set -uo pipefail
cd /src/atk-kernel
export ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
export GATE_USD_MIN="${GATE_USD_MIN:-0.0055}" GATE_USD_TOTAL="${GATE_USD_TOTAL:-2}" GATE_USD_LOTE="${GATE_USD_LOTE:-0.40}"
mountpoint -q /data || { echo SEM_VOLUME; exit 31; }
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -c1-64)
root=/data/lean/$key
test -f "$root/cache-ready" && test -d "$root/lake" || { echo CACHE_AUSENTE; exit 32; }
exec 9>"$root/lock"
flock -n 9 || { echo LOCK_OCUPADO; exit 33; }
if test -L .lake; then :; elif test -e .lake; then mv .lake ".lake.image.$$"; ln -s "$root/lake" .lake; else ln -s "$root/lake" .lake; fi
out="$root/cobertura-20261229"
mkdir -p "$out"
lean --version
echo "COBERTURA_INICIO src=${RAILWAY_GIT_COMMIT_SHA:-vazio}"
python3 -I gate/delta_lotes.py "$out"
rc=$?
sha256sum "$out/delta.jsonl" 2>/dev/null
echo "COBERTURA_FIM rc=$rc"
