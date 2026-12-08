#!/usr/bin/env bash
# Instala elan e o toolchain do projeto (lido de lean-toolchain). Precisa de rede para github.com e releases.lean-lang.org.
# Uso (de atk-kernel/):  bash scripts/elan/instalar_elan.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
TC="$(cat lean-toolchain)"
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  echo "[elan] instalando elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  bash /tmp/elan-init.sh -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
echo "[elan] toolchain: $TC"
elan toolchain install "$TC"
elan default "$TC"
lean --version
lake --version
echo "[elan] ok. Próximo: bash scripts/elan/rodar_tudo.sh"
