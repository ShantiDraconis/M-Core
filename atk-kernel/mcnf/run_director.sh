#!/bin/sh
# Shanti Draconis (diretor): varre os ramos dos repositórios públicos e roda o arquiteto
# (auditor universal_green.py + agentes) numa cópia descartável de atk-kernel.
# Somente leitura: nenhum Lean é executado, nenhum arquivo versionado muda, nenhum certificado é emitido.
set -eu
KERNEL="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${DIRECTOR_OUT:-/data}"
mkdir -p "$OUT" 2>/dev/null || true
[ -w "$OUT" ] || OUT=/tmp/director-out
mkdir -p "$OUT"
STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
SWEEP="$(mktemp -d)"
REPOS=""
for r in ${DIRECTOR_REPOS:-ShantiDraconis/M-Core}; do
  d="$SWEEP/$(basename "$r").git"
  if git clone -q --bare --depth 1 --no-single-branch "https://github.com/$r" "$d"; then
    REPOS="$REPOS $d"
  else
    echo "SHANTI_SWEEP_CLONE_FAILED $r" >&2
  fi
done
cd "$KERNEL"
set +e
# shellcheck disable=SC2086
node mcnf/shanti_director.mjs arquiteto $REPOS > "$OUT/arquiteto-$STAMP.json"
rc=$?
set -e
cat "$OUT/arquiteto-$STAMP.json"
echo "SHANTI_DIRECTOR_EXIT rc=$rc out=$OUT/arquiteto-$STAMP.json"
rm -rf "$SWEEP"
exit "$rc"
