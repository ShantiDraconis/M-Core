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
exec node atk-kernel/mcnf/continuous_runner.mjs
