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
# Log only a one-line summary (Railway drops lines above 500/s); the full JSON stays in $OUT.
node -e '
const r=require(process.argv[1]);
console.log("SHANTI_DIRECTOR_SUMMARY "+JSON.stringify({auditor:r.auditor,executados:r.executados,falhas:r.falhas,
 fila:r.pacotes_sem_executor_de_IA,portoes:(r.portoes||[]).map(p=>p.linha+":"+p.estado),
 varredura:(r.varredura||[]).map(v=>({repo:v.repo,ramos:v.ramos,versoes_lean:v.versoes_lean,candidatos:(v.candidatos||[]).length,erro:v.erro})),
 nos:r.nos&&{arquivos:r.nos.arquivos_lean_distintos,por_linha:r.nos.por_linha},
 lean_executado:r.lean_executado,certificado_emitido:r.certificado_emitido}));' "$OUT/arquiteto-$STAMP.json" || echo "SHANTI_DIRECTOR_SUMMARY_FAILED"
echo "SHANTI_DIRECTOR_EXIT rc=$rc out=$OUT/arquiteto-$STAMP.json"
# Composição total das rotas: procura a cadeia exata que fecha cada linha.
if [ -n "$REPOS" ]; then
  set +e
  # shellcheck disable=SC2086
  node mcnf/shanti_director.mjs fechamento $REPOS > "$OUT/fechamento-$STAMP.json"
  rf=$?
  set -e
  node -e '
const r=require(process.argv[1]);
const linhas=Object.fromEntries(Object.entries(r.por_linha).map(([l,x])=>[l,{fecha:x.fecha,sem_prova_externa:x.fecha_sem_prova_externa,
 cadeias:x.cadeias.map(c=>c.por.teorema+(c.externa?" (externa)":"")),
 pecas:(x.pecas_estabelecidas||[]).map(p=>p.papel.join("+")+":"+p.alvo.slice(0,40)+(p.externa?" (externa)":"")),rotas:x.rotas_restantes,
 faltam:x.premissas_abertas_mais_frequentes.slice(0,3).map(([p,n])=>p.slice(0,60)+" x"+n)}]));
console.log("SHANTI_FECHAMENTO_SUMMARY "+JSON.stringify({implicacoes:r.implicacoes,teoremas_sem_hipoteses:r.teoremas_sem_hipoteses,
 estabelecidos_por_composicao:r.estabelecidos_por_composicao,False_estabelecido:r.inconsistencia.False_estabelecido,linhas,
 certificado_emitido:r.certificado_emitido}));' "$OUT/fechamento-$STAMP.json" || echo "SHANTI_FECHAMENTO_SUMMARY_FAILED"
  echo "SHANTI_FECHAMENTO_EXIT rc=$rf out=$OUT/fechamento-$STAMP.json"
  [ "$rc" -ne 0 ] || rc=$rf
fi
rm -rf "$SWEEP"
exit "$rc"
