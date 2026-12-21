#!/bin/sh
# Shanti Draconis (diretor): varre os ramos dos repositórios e roda o arquiteto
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
# Repositórios a varrer (todas as branches de cada um, profundidade 1):
#   DIRECTOR_REPOS="dono/repo dono/repo2"  lista explícita (padrão: ShantiDraconis/M-Core)
#   DIRECTOR_REPOS=all                       todos os repositórios de DIRECTOR_OWNER (padrão ShantiDraconis);
#                                            sem GITHUB_TOKEN só os públicos; com ele, também os privados.
#   DIRECTOR_INCLUDE_FORKS=1                 inclui forks (por padrão ficam fora: código externo)
#   GITHUB_TOKEN                             token do GitHub só de leitura (Contents e Metadata: Read)
#   DIRECTOR_DEPTH                           commits de histórico por branch (padrão 1 = só a ponta; 0 = histórico todo)
export GIT_TERMINAL_PROMPT=0
B64=""
if [ -n "${GITHUB_TOKEN:-}" ]; then B64="$(printf 'x-access-token:%s' "$GITHUB_TOKEN" | base64 | tr -d '\n')"; fi
DEPTH="${DIRECTOR_DEPTH:-1}"
PROF="--depth $DEPTH"; [ "$DEPTH" = 0 ] && PROF=""
clonar() {
  # shellcheck disable=SC2086
  if [ -n "$B64" ]; then
    git -c "http.https://github.com/.extraheader=Authorization: Basic $B64" clone -q --bare $PROF --no-single-branch "https://github.com/$1" "$2"
  else
    git clone -q --bare $PROF --no-single-branch "https://github.com/$1" "$2"
  fi
}
LISTA="${DIRECTOR_REPOS:-ShantiDraconis/M-Core}"
if [ "$LISTA" = all ]; then
  LISTA="$(node -e '
const tok=process.env.GITHUB_TOKEN,owner=process.env.DIRECTOR_OWNER||"ShantiDraconis",forks=process.env.DIRECTOR_INCLUDE_FORKS==="1";
(async()=>{const out=[];for(let p=1;p<=50;p++){
 const url=tok?`https://api.github.com/user/repos?per_page=100&page=${p}&affiliation=owner`
             :`https://api.github.com/users/${owner}/repos?per_page=100&page=${p}&type=owner`;
 const r=await fetch(url,{headers:{accept:"application/vnd.github+json","user-agent":"shanti-director",...(tok?{authorization:"Bearer "+tok}:{})}});
 if(!r.ok){console.error("SHANTI_SWEEP_LIST_FAILED http "+r.status);process.exit(1);}
 const j=await r.json();if(!j.length)break;
 for(const x of j){if(x.owner.login.toLowerCase()!==owner.toLowerCase()||x.archived||(x.fork&&!forks))continue;out.push(x.full_name);}}
 console.log(out.join(" "));})().catch(e=>{console.error("SHANTI_SWEEP_LIST_FAILED "+e.message);process.exit(1);});')" || LISTA="ShantiDraconis/M-Core"
fi
# Impressão digital barata (git ls-remote, sem clonar): se nenhum ramo de nenhum repositório mudou e o código do
# diretor é o mesmo, a varredura anterior continua válida e nada é refeito (DIRECTOR_FORCAR=1 força).
IMPRESSAO="$( { for r in $LISTA; do
    if [ -n "$B64" ]; then git -c "http.https://github.com/.extraheader=Authorization: Basic $B64" ls-remote --heads "https://github.com/$r" 2>/dev/null
    else git ls-remote --heads "https://github.com/$r" 2>/dev/null; fi | sed "s|^|$r |"
  done; cat "$KERNEL"/mcnf/*.py "$KERNEL"/mcnf/*.mjs "$KERNEL"/mcnf/*.sh 2>/dev/null; echo "$DEPTH ${DIRECTOR_CENSO:-0} ${MCORE_SEM_PROVA_EXTERNA:-0}"; } | sha256sum | cut -c1-16)"
if [ "${DIRECTOR_FORCAR:-0}" != 1 ] && [ -f "$OUT/impressao.txt" ] && [ "$(cat "$OUT/impressao.txt")" = "$IMPRESSAO" ] \
   && ls "$OUT"/arquiteto-*.json >/dev/null 2>&1; then
  echo "SHANTI_DIRETOR_SEM_MUDANCA impressao=$IMPRESSAO (varredura anterior reaproveitada; nada recompilado)"
  rm -rf "$SWEEP"
  exit 0
fi
total=0; ok=0
for r in $LISTA; do
  total=$((total+1))
  d="$SWEEP/$(basename "$r").git"
  if clonar "$r" "$d" 2>/dev/null; then
    REPOS="$REPOS $d"; ok=$((ok+1))
  else
    echo "SHANTI_SWEEP_CLONE_FAILED $r" >&2
  fi
done
echo "SHANTI_SWEEP_REPOS total=$total clonados=$ok profundidade=$DEPTH privados_incluidos=$([ -n "$B64" ] && echo sim || echo nao)"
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
# Registro de commits: checkpoint por repositório, com índice inverso de JSONs e candidatos por obrigação.
if [ -n "$REPOS" ]; then
  if python3 mcnf/commit_registry.py --saida "$OUT/commits" $REPOS; then
    echo "SHANTI_COMMITS_EXIT rc=0 out=$OUT/commits/COMMIT_INDEX.json"
  else
    echo "SHANTI_COMMITS_EXIT rc=1 (checkpoints preservados; nova tentativa na próxima rodada)"
    [ "$rc" -ne 0 ] || rc=1
  fi
fi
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
 faltam:x.premissas_abertas_mais_frequentes.slice(0,3).map(([p,n])=>p.slice(0,60)+" x"+n),
 vacuo:x.fecha_vacuo_por_False,folhas:(x.folhas||[]).slice(0,6)}]));
console.log("SHANTI_FECHAMENTO_SUMMARY "+JSON.stringify({implicacoes:r.implicacoes,teoremas_sem_hipoteses:r.teoremas_sem_hipoteses,
 estabelecidos_por_composicao:r.estabelecidos_por_composicao,False_estabelecido:r.inconsistencia.False_estabelecido,
 False_folhas:r.inconsistencia.folhas,filtros:r.filtros,linhas,
 certificado_emitido:r.certificado_emitido}));' "$OUT/fechamento-$STAMP.json" || echo "SHANTI_FECHAMENTO_SUMMARY_FAILED"
  echo "SHANTI_FECHAMENTO_EXIT rc=$rf out=$OUT/fechamento-$STAMP.json"
  [ "$rc" -ne 0 ] || rc=$rf
fi
# Evidências JSON de todos os repositórios, branches e histórico, consolidadas por obrigação.
if [ -n "$REPOS" ]; then
  set +e
  # shellcheck disable=SC2086
  python3 mcnf/evidencias.py --obrigacoes scripts/obligations.json --portoes scripts/terminal_gates.json \
    --saida "$OUT/evidencias-$STAMP.json" $REPOS && cp "$OUT/evidencias-$STAMP.json" "$OUT/evidencias.json"
  echo "SHANTI_EVIDENCIAS_EXIT rc=$? out=$OUT/evidencias-$STAMP.json"
  # Censo: todo .lean distinto (todas as branches e histórico) extraído para ser testado no kernel aos poucos.
  if [ "${DIRECTOR_CENSO:-0}" = 1 ]; then
    # shellcheck disable=SC2086
    python3 mcnf/censo_extrair.py --saida "$OUT/censo" $REPOS || echo "SHANTI_CENSO_EXTRACAO_FALHOU"
  fi
  # Preserva tudo: as 3 rodadas mais recentes ficam abertas; as anteriores vão compactadas para historico/.
  mkdir -p "$OUT/historico"
  for pfx in arquiteto fechamento evidencias; do
    ls -1t "$OUT/$pfx"-*.json 2>/dev/null | tail -n +4 | while read -r f; do gzip -9 -c "$f" > "$OUT/historico/$(basename "$f").gz" && rm -f "$f"; done
  done
  echo "SHANTI_HISTORICO $(du -sh "$OUT/historico" 2>/dev/null | cut -f1) livre=$(df -h "$OUT" 2>/dev/null | awk 'NR==2{print $4}')"
  set -e
fi
# Só grava a impressão se tudo foi clonado e analisado: repositório que falhou é tentado de novo no próximo ciclo.
[ "$rc" -eq 0 ] && [ "$ok" -eq "$total" ] && echo "$IMPRESSAO" > "$OUT/impressao.txt"
rm -rf "$SWEEP"
exit "$rc"
