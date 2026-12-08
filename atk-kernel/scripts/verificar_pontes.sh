#!/usr/bin/env bash
# Compila só os três módulos novos (e dependências), sem GitHub Actions.
# Uso, de qualquer pasta do clone:  bash atk-kernel/scripts/verificar_pontes.sh
set -uo pipefail
cd "$(dirname "$0")/.."
if ! command -v lake >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none || exit 1
  export PATH="$HOME/.elan/bin:$PATH"
fi
lake exe cache get || exit 1
mkdir -p reports
resumo=reports/pontes_resumo.txt
git rev-parse HEAD > "$resumo"
for m in BealConfronto PonteNS Rotas; do
  log="reports/pontes_$m.log"
  echo "=== ATK.$m"
  if lake build "ATK.$m" 2>&1 | tee "$log"; then r=COMPILOU; else r=FALHOU; fi
  # reexecuta o arquivo para listar os axiomas mesmo quando o build já estava em cache
  [ "$r" = COMPILOU ] && lake env lean "ATK/$m.lean" > "reports/pontes_$m.axiomas" 2>&1
  [ "$r" = COMPILOU ] && grep -q sorryAx "reports/pontes_$m.axiomas" && r=TEM_SORRY
  echo "ATK.$m $r" >> "$resumo"
done
echo; echo "===== RESUMO (copie e cole na conversa) ====="
cat "$resumo"
cat reports/pontes_*.axiomas 2>/dev/null
for m in BealConfronto PonteNS Rotas; do
  grep -q "ATK.$m FALHOU" "$resumo" && { echo "--- erros de $m"; grep -A12 '^error' "reports/pontes_$m.log" | head -60; }
done
true
