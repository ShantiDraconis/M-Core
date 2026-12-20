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
# Lotes manuais (executor = Claude na conversa): atk-kernel/mcnf/trabalho/<lote>/<tarefa>.json, no mesmo formato
# que o diretor grava; o kernel verifica cada um a cada deploy.
if [ "$MCORE_VERIFY" = 1 ] && [ -d atk-kernel/mcnf/trabalho ]; then
  for lote in atk-kernel/mcnf/trabalho/*/; do
    [ -d "$lote" ] || continue
    nome=$(basename "$lote"); dest="$MCORE_STATE_DIR/manual/$nome"
    rm -rf "$dest"; mkdir -p "$dest"; cp "$lote"*.json "$dest"/
    echo "SHANTI_LOTE_MANUAL $nome $(node atk-kernel/mcnf/verificar_lean.mjs "$dest")"
  done
fi
exec node atk-kernel/mcnf/continuous_runner.mjs
