#!/bin/sh
# Shanti Draconis com executores de IA (serviço do Railway). Ver atk-kernel/mcnf/AGENTES_IA.md.
set -eu
cd "$(dirname "$0")/../.."
export MCORE_STATE_DIR="${MCORE_STATE_DIR:-/data/agentes}"
# Pausa só da parte paga (agentes). Diretor, censo, lotes e registro rodam sempre (sem tokens), e cada execução
# grava SAUDE.json e a linha SHANTI_SAUDE no log.
AGENTES_PAUSADO=""
# Trava de custo (travas_custo.mjs): com TRAVA_AGENTES.json e sem MCORE_DESTRAVAR igual ao id, os agentes não rodam.
if [ -f "$MCORE_STATE_DIR/TRAVA_AGENTES.json" ]; then
  trava_info="$(node -e 'try{const t=JSON.parse(require("fs").readFileSync(process.argv[1],"utf8"));console.log((t.id||"")+" "+JSON.stringify(t))}catch{console.log("? {}")}' "$MCORE_STATE_DIR/TRAVA_AGENTES.json")"
  if [ "${MCORE_DESTRAVAR:-}" != "${trava_info%% *}" ]; then
    echo "SHANTI_AGENTES_TRAVADO ${trava_info#* }"
    AGENTES_PAUSADO="trava ${trava_info%% *}"
  fi
fi
# Teto global de ciclos, persistente no volume: com MCORE_CICLO_FINAL=N, nenhum ciclo de agentes passa do ciclo N.
case "${MCORE_CICLO_FINAL:-}" in ''|*[!0-9]*) ;; *)
  if [ -z "$AGENTES_PAUSADO" ] && [ "$MCORE_CICLO_FINAL" -gt 0 ] && [ -f "$MCORE_STATE_DIR/runtime.json" ]; then
    ciclo_atual="$(node -e 'try{const r=JSON.parse(require("fs").readFileSync(process.argv[1],"utf8"));console.log(Math.floor(Number(r.cycle))||0)}catch{console.log(0)}' "$MCORE_STATE_DIR/runtime.json")"
    if [ "$ciclo_atual" -ge "$MCORE_CICLO_FINAL" ]; then
      echo "SHANTI_AGENTES_TETO {\"ciclo\":$ciclo_atual,\"final\":$MCORE_CICLO_FINAL}"
      AGENTES_PAUSADO="teto ciclo $ciclo_atual de $MCORE_CICLO_FINAL"
    fi
  fi;;
esac
SAUDE_DIRETOR=desligado; SAUDE_CENSO=desligado; SAUDE_KERNEL=desligado; SAUDE_DIRETA=ok; SAUDE_POS=ok
SAUDE_INICIO="$(date +%s)"
export MCORE_WORKER="${MCORE_WORKER:-$PWD/atk-kernel/mcnf/worker_ia.mjs}"
export MCORE_VERIFY="${MCORE_VERIFY:-1}"
if [ "$MCORE_VERIFY" = 1 ] && [ -z "${MCORE_LEAN_CMD:-}" ]; then
  # HTTP/2 Git failures are transient; bound retry time and preserve existing Git config.
  prepara_kernel() (
    cd atk-kernel
    lean --version || exit 1
    limite="${MCORE_KERNEL_PREP_TIMEOUT:-240}"
    timeout "${limite}s" lake exe cache get && exit 0
    n="${GIT_CONFIG_COUNT:-0}"
    case "$n" in ''|*[!0-9]*) n=0;; esac
    for tentativa in 2 3; do
      echo "SHANTI_KERNEL_RETRY tentativa=$tentativa http=1.1" >&2
      sleep 3
      env "GIT_CONFIG_KEY_$n=http.version" "GIT_CONFIG_VALUE_$n=HTTP/1.1" GIT_CONFIG_COUNT="$((n+1))" \
        timeout "${limite}s" lake exe cache get && exit 0
    done
    exit 1
  )
  if prepara_kernel; then
    echo "SHANTI_AGENTES_KERNEL_PRONTO"; SAUDE_KERNEL=pronto
  else
    echo "SHANTI_AGENTES_KERNEL_INDISPONIVEL: respostas ficam sem verificação" >&2
    export MCORE_VERIFY=0; SAUDE_KERNEL=indisponivel
  fi
fi
mkdir -p "$MCORE_STATE_DIR/registro"
export MCORE_DIRECT_REPORT="$MCORE_STATE_DIR/registro/direct-terminal-$(date -u +%Y%m%dT%H%M%SZ)-$.json"
# Direct route is independent of director history and manual auxiliary batches.
direto_indisponivel=""
[ "$MCORE_VERIFY" = 1 ] && [ -z "${MCORE_LEAN_CMD:-}" ] || direto_indisponivel="--kernel-unavailable"
python3 atk-kernel/scripts/direct_terminal.py --root atk-kernel --output "$MCORE_DIRECT_REPORT" \
  --timeout "${MCORE_DIRECT_TIMEOUT:-180}" $direto_indisponivel || { echo "SHANTI_DIRECT_TERMINAL_FALHOU"; SAUDE_DIRETA=falhou; }
# Orquestrador único: o diretor roda aqui mesmo (todas as branches, histórico, evidências e extração do censo),
# e as evidências por obrigação vão dentro de cada pacote dos agentes.
if [ "${MCORE_DIRETOR_INLINE:-0}" = 1 ]; then
  SAUDE_DIRETOR=ok
  DIRECTOR_OUT="$MCORE_STATE_DIR/diretor" DIRECTOR_CENSO="${MCORE_CENSO:-0}" sh atk-kernel/mcnf/run_director.sh \
    || { echo "SHANTI_DIRETOR_FALHOU (seguindo com o que existir)"; SAUDE_DIRETOR=falhou; }
  [ -f "$MCORE_STATE_DIR/diretor/evidencias.json" ] && export MCORE_EVIDENCIAS="$MCORE_STATE_DIR/diretor/evidencias.json"
fi
# Lotes manuais (executor = Claude na conversa): atk-kernel/mcnf/trabalho/<lote>/<tarefa>.json, no mesmo formato
# que o diretor grava. Vêm antes do censo; o cache do kernel evita recompilar lote que não mudou.
if [ "$MCORE_VERIFY" = 1 ] && [ -d atk-kernel/mcnf/trabalho ]; then
  for lote in atk-kernel/mcnf/trabalho/*/; do
    [ -d "$lote" ] || continue
    nome=$(basename "$lote"); dest="$MCORE_STATE_DIR/manual/$nome"
    rm -rf "$dest"; mkdir -p "$dest"; cp "$lote"*.json "$dest"/
    echo "SHANTI_LOTE_MANUAL $nome $(node atk-kernel/mcnf/verificar_lean.mjs "$dest")"
    # Motivo de cada falha no log (sem isso só o resumo aparece e a correção fica às cegas).
    node -e 'const v=require(require("path").resolve(process.argv[1]));for(const r of v.resultados||[])if(r.estado!=="KERNEL_OK")console.log("SHANTI_LOTE_FALHA "+JSON.stringify({lote:process.argv[2],job:r.job,estado:r.estado,motivo:String(r.motivo||"").slice(0,600)}))' "$dest/verificacao.json" "$nome" 2>/dev/null || true
  done
fi
# OPEN_MATH e CLOSED_MATH como vetores que convergem (lógico, quantitativo, residual), com histórico por execução.
python3 atk-kernel/mcnf/convergencia.py --obrigacoes atk-kernel/scripts/obligations.json --portoes atk-kernel/scripts/terminal_gates.json \
  --arquiteto "$(ls -1t "$MCORE_STATE_DIR"/diretor/arquiteto-*.json 2>/dev/null | head -1)" \
  --censo "$MCORE_STATE_DIR/censo/catalogo.json" --historico "$MCORE_STATE_DIR/convergencia.json" || { echo "SHANTI_CONVERGENCIA_FALHOU"; SAUDE_POS=falhou; }
python3 atk-kernel/mcnf/resolucao.py "$MCORE_STATE_DIR/registro/RESOLUCAO_100.json" || { echo "SHANTI_RESOLUCAO_FALHOU"; SAUDE_POS=falhou; }
python3 atk-kernel/mcnf/evidencia_fde.py "$MCORE_STATE_DIR/registro/EVIDENCIA_FDE.json" || { echo "SHANTI_EVIDENCIA_FDE_FALHOU"; SAUDE_POS=falhou; }
python3 atk-kernel/mcnf/registro.py "$MCORE_STATE_DIR" --historico --etapa=antes_do_censo || { echo "SHANTI_REGISTRO_FALHOU"; SAUDE_POS=falhou; }
# Censo por último (cauda longa): resultados dos lotes e da convergência já saíram e estão gravados.
# Censo: compila no kernel os próximos MCORE_CENSO_POR_CICLO arquivos .lean e atualiza o catálogo V/F/C/N.
if [ "${MCORE_CENSO:-0}" = 1 ] && [ "$MCORE_VERIFY" = 1 ] && [ -f "$MCORE_STATE_DIR/diretor/censo/indice.json" ]; then
  # Build da ATK só por opção explícita: com 8 GB ele morreu por memória (21/12) depois de ~40 min de CPU paga.
  # Arquivos que importam o projeto são registrados sem compilar (DEPENDE_DO_PROJETO).
  # MCORE_CENSO_ATK=1: build incremental da ATK com a saída no volume (delta entre ciclos). Um build morto por memória
  # ou pelo limite de tempo não perde os módulos prontos; o próximo ciclo continua. Exige espaço livre no volume.
  if [ "${MCORE_CENSO_ATK:-0}" = 1 ] && [ -z "${MCORE_LEAN_CMD:-}" ]; then
    ATKB="$MCORE_STATE_DIR/atk-build"; livre=$(df -m "$MCORE_STATE_DIR" | awk 'NR==2{print $4}')
    if [ "${livre:-0}" -lt "${MCORE_ATK_MIN_LIVRE_MB:-2500}" ]; then
      echo "SHANTI_CENSO_ATK_SEM_ESPACO livre_mb=$livre (precisa de ${MCORE_ATK_MIN_LIVRE_MB:-2500}; aumentar o volume é decisão do usuário)"
    else
      mkdir -p "$ATKB" atk-kernel/.lake && rm -rf atk-kernel/.lake/build && ln -s "$ATKB" atk-kernel/.lake/build
      if (cd atk-kernel && LEAN_NUM_THREADS=1 timeout "${MCORE_ATK_MAX_MIN:-30}m" lake build ATK >/dev/null 2>&1); then
        touch "$ATKB/.completo"; export MCORE_CENSO_ATK_PRONTO=1
        echo "SHANTI_CENSO_ATK_PRONTO oleans=$(find "$ATKB" -name '*.olean' | wc -l)"
      else
        rm -f "$ATKB/.completo"
        echo "SHANTI_CENSO_ATK_PARCIAL oleans=$(find "$ATKB" -name '*.olean' | wc -l) (continua no próximo ciclo)"
      fi
    fi
  fi
  SAUDE_CENSO=ok
  MCORE_LEAN_TIMEOUT="${MCORE_CENSO_TIMEOUT:-300}" node atk-kernel/mcnf/censo.mjs "$MCORE_STATE_DIR/diretor/censo" "$MCORE_STATE_DIR/censo" \
    || { echo "SHANTI_CENSO_FALHOU"; SAUDE_CENSO=falhou; }
fi
python3 atk-kernel/mcnf/registro.py "$MCORE_STATE_DIR" --historico --etapa=fim || echo "SHANTI_REGISTRO_FALHOU"
# Ciclo dos agentes; depois, relatório e arquivos do ciclo no GitHub (publicar_ciclo.mjs, segredos mascarados).
set +e
if [ -n "$AGENTES_PAUSADO" ]; then
  echo "SHANTI_AGENTES_PAUSADO {\"motivo\":\"$AGENTES_PAUSADO\"}"; rc=0; SAUDE_AGENTES=pausado
else
  node atk-kernel/mcnf/continuous_runner.mjs; rc=$?
  if [ "$rc" = 0 ]; then SAUDE_AGENTES=executado; else SAUDE_AGENTES=falhou; fi
fi
SAUDE_DIRETOR="$SAUDE_DIRETOR" SAUDE_CENSO="$SAUDE_CENSO" SAUDE_KERNEL="$SAUDE_KERNEL" SAUDE_AGENTES="$SAUDE_AGENTES" \
  SAUDE_DIRETA="$SAUDE_DIRETA" SAUDE_POS="$SAUDE_POS" SAUDE_INICIO="$SAUDE_INICIO" SAUDE_RELATORIO_DIRETO="$MCORE_DIRECT_REPORT" \
  SAUDE_PAUSA="$AGENTES_PAUSADO" node atk-kernel/mcnf/saude.mjs "$MCORE_STATE_DIR" || echo "SHANTI_SAUDE_FALHOU"
node atk-kernel/mcnf/publicar_ciclo.mjs "$MCORE_STATE_DIR" || echo "SHANTI_PUBLICACAO_FALHOU"
exit $rc
