#!/usr/bin/env bash
# Síntese 29/12: (1) recompila PrimitiveReplay corrigido e os 9 D256Tail bloqueados (delta_lotes);
# (2) audita os 7 módulos de e801ec7 sem #print axioms (Axiomas.lean); (3) oráculo de busca (Busca.lean).
# Mesmo pino da main, cache persistente de /data. Rodada paga pedida pelo titular em 2026-12-29 10:12.
set -euo pipefail
cd /src/atk-kernel
export ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
export GATE_USD_MIN="${GATE_USD_MIN:-0.0055}" GATE_USD_TOTAL="${GATE_USD_TOTAL:-1}" GATE_USD_LOTE="${GATE_USD_LOTE:-0.40}"
mountpoint -q /data || { echo SEM_VOLUME; exit 31; }
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -c1-64)
root=/data/lean/$key
test -f "$root/cache-ready" && test -d "$root/lake" || { echo CACHE_AUSENTE; exit 32; }
exec 9>"$root/lock"
flock -n 9 || { echo LOCK_OCUPADO; exit 33; }
if test -L .lake; then :; elif test -e .lake; then mv .lake ".lake.image.$$"; ln -s "$root/lake" .lake; else ln -s "$root/lake" .lake; fi
out="$root/sintese-20261229"; mkdir -p "$out"
lean --version
echo "SINTESE_INICIO src=${RAILWAY_GIT_COMMIT_SHA:-vazio}"
python3 -I gate/delta_lotes.py "$out"; echo "SINTESE_DELTA_RC $?"
timeout 1800 lake env lean pino-sintese-20261229/Axiomas.lean > "$out/axiomas.log" 2>&1; echo "SINTESE_AXIOMAS_RC $?"
sed 's/^/AXIOMAS_LINHA /' "$out/axiomas.log"
python3 - "$out/axiomas.log" <<'PY'
import re, sys
lines = open(sys.argv[1]).read().splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = [s for s in lines if "depends on axioms" in s or "does not depend on any axioms" in s]
assert rows, "no axiom audit results"
for s in rows:
    if "depends on axioms" in s:
        m = re.search(r"\[([^\]]*)\]", s)
        assert m and set(x.strip() for x in m.group(1).split(",") if x.strip()) <= allowed, s
print("AXIOMAS_FORA_DO_PADRAO 0")
PY
busca_rc=0
timeout 3600 lake env lean pino-sintese-20261229/Busca.lean > "$out/busca.log" 2>&1 || busca_rc=$?
echo "SINTESE_BUSCA_RC $busca_rc"
sed 's/^/BUSCA_LINHA /' "$out/busca.log"
sha256sum "$out"/*.log "$out/delta.jsonl" 2>/dev/null
if test "$busca_rc" -ne 0; then
  echo SINTESE_BUSCA_INCONCLUSIVA
  exit "$busca_rc"
fi
echo SINTESE_FIM
