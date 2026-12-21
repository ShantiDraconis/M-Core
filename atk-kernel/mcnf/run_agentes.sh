#!/bin/sh
# Shanti Draconis com executores de IA (serviço do Railway). Ver atk-kernel/mcnf/AGENTES_IA.md.
set -eu
cd "$(dirname "$0")/../.."
export MCORE_STATE_DIR="${MCORE_STATE_DIR:-/data/agentes}"
export MCORE_WORKER="${MCORE_WORKER:-$PWD/atk-kernel/mcnf/worker_ia.mjs}"
export MCORE_VERIFY="${MCORE_VERIFY:-1}"
if [ "$MCORE_VERIFY" = 1 ] && [ -z "${MCORE_LEAN_CMD:-}" ]; then
  if (cd atk-kernel && lean --version && lake exe cache get); then
    echo "SHANTI_AGENTES_KERNEL_PRONTO"
  else
    echo "SHANTI_AGENTES_KERNEL_INDISPONIVEL: respostas ficam sem verificação" >&2
    export MCORE_VERIFY=0
  fi
fi
mkdir -p "$MCORE_STATE_DIR"
# Orquestrador único: o diretor roda aqui mesmo (todas as branches, histórico, evidências e extração do censo),
# e as evidências por obrigação vão dentro de cada pacote dos agentes.
if [ "${MCORE_DIRETOR_INLINE:-0}" = 1 ]; then
  DIRECTOR_OUT="$MCORE_STATE_DIR/diretor" DIRECTOR_CENSO="${MCORE_CENSO:-0}" sh atk-kernel/mcnf/run_director.sh \
    || echo "SHANTI_DIRETOR_FALHOU (seguindo com o que existir)"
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
  done
fi
# OPEN_MATH e CLOSED_MATH como vetores que convergem (lógico, quantitativo, residual), com histórico por execução.
python3 atk-kernel/mcnf/convergencia.py --obrigacoes atk-kernel/scripts/obligations.json --portoes atk-kernel/scripts/terminal_gates.json \
  --arquiteto "$(ls -1t "$MCORE_STATE_DIR"/diretor/arquiteto-*.json 2>/dev/null | head -1)" \
  --censo "$MCORE_STATE_DIR/censo/catalogo.json" --historico "$MCORE_STATE_DIR/convergencia.json" || echo "SHANTI_CONVERGENCIA_FALHOU"
python3 atk-kernel/mcnf/registro.py "$MCORE_STATE_DIR" --historico --etapa=antes_do_censo || echo "SHANTI_REGISTRO_FALHOU"
# Censo por último (cauda longa): resultados dos lotes e da convergência já saíram e estão gravados.
# Censo: compila no kernel os próximos MCORE_CENSO_POR_CICLO arquivos .lean e atualiza o catálogo V/F/C/N.
if [ "${MCORE_CENSO:-0}" = 1 ] && [ "$MCORE_VERIFY" = 1 ] && [ -f "$MCORE_STATE_DIR/diretor/censo/indice.json" ]; then
  # Build da ATK só por opção explícita: com 8 GB ele morreu por memória (21/12) depois de ~40 min de CPU paga.
  # Arquivos que importam o projeto são registrados sem compilar (DEPENDE_DO_PROJETO).
  if [ "${MCORE_CENSO_ATK:-0}" = 1 ] && [ -z "${MCORE_LEAN_CMD:-}" ]; then
    (cd atk-kernel && LEAN_NUM_THREADS=2 lake build ATK >/dev/null 2>&1) && echo "SHANTI_CENSO_ATK_PRONTO" || echo "SHANTI_CENSO_ATK_SEM_BUILD"
  fi
  MCORE_LEAN_TIMEOUT="${MCORE_CENSO_TIMEOUT:-300}" node atk-kernel/mcnf/censo.mjs "$MCORE_STATE_DIR/diretor/censo" "$MCORE_STATE_DIR/censo" \
    || echo "SHANTI_CENSO_FALHOU"
fi
python3 atk-kernel/mcnf/registro.py "$MCORE_STATE_DIR" --historico --etapa=fim || echo "SHANTI_REGISTRO_FALHOU"
exec node atk-kernel/mcnf/continuous_runner.mjs
