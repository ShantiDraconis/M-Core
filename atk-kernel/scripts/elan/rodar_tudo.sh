#!/usr/bin/env bash
# Pipeline completo: toolchain -> cache do Mathlib -> lake build -> rascunhos Lean -> auditor -> agentes -> registro.
# Cada etapa grava log em mcnf/logs/. NENHUMA etapa edita terminal_gates.json à mão; o status é recalculado.
# Uso (de atk-kernel/):  bash scripts/elan/rodar_tudo.sh [--sem-build]
set -uo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
L=mcnf/logs; mkdir -p "$L"
falhas=0
etapa() { local nome="$1"; shift; echo "== $nome"; if "$@" >"$L/$nome.log" 2>&1; then echo "   ok"; else echo "   FALHOU (veja $L/$nome.log)"; falhas=$((falhas+1)); return 1; fi; }

command -v lake >/dev/null 2>&1 || { echo "lake não encontrado: rode bash scripts/elan/instalar_elan.sh"; exit 2; }
echo "toolchain: $(cat lean-toolchain) | $(lean --version)"

if [ "${1:-}" != "--sem-build" ]; then
  etapa cache_mathlib lake exe cache get || true      # acelera: baixa .olean do Mathlib
  etapa lake_build lake build
fi

# Rascunhos nunca compilados (escritos sem Lean): cada arquivo isolado; erro aqui é ajuste de nome de lema.
for f in mcnf/rascunhos_lean/*.lean mcnf/MCNF.lean mcnf/EstadoClasse.lean mcnf/EstadoMultiforma.lean mcnf/Admissao.lean mcnf/ProvadoClasse.lean mcnf/DecomposicaoRH.lean; do
  [ -f "$f" ] && etapa "rascunho_$(basename "$f" .lean)" lake env lean "$f"
done

# Auditor (única autoridade): recalcula status e TSV a partir do kernel.
etapa status_calculado python3 scripts/status_calculado.py --rodar

# Agentes e registro (leem o TSV/JSON recalculados).
for a in agente_provador agente_mcnf agente_juiz agentes_equipe agentes21 agentes42 registro_agentes agente_certificador; do
  etapa "agente_$a" python3 -I "mcnf/$a.py"
done
etapa agentes_pesquisa node mcnf/agentes_pesquisa.mjs plan

echo
echo "Etapas com falha: $falhas   (logs em $L/)"
echo "Para me devolver: envie $L/lake_build.log e os rascunho_*.log que falharam."
exit "$falhas"
