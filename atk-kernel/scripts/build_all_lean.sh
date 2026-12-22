#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  actual_sha="$(git rev-parse HEAD)"
else
  actual_sha="${RAILWAY_GIT_COMMIT_SHA:-}"
fi
[[ "$actual_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "SOURCE_SHA_UNVERIFIED"; exit 1; }
if [[ -n "${TARGET_SHA:-}" && "$actual_sha" != "$TARGET_SHA" ]]; then
  echo "SOURCE_SHA_MISMATCH actual=$actual_sha expected=$TARGET_SHA"; exit 1
fi
echo "SOURCE_SHA=$actual_sha"
cat lean-toolchain
lake env lean --version
if [[ "${CLEAN_BUILD:-0}" == 1 ]]; then lake clean; fi
mkdir -p audit-build
status=0
count=0
passed=0
failed=0
: > audit-build/results.tsv
# Módulos que importam a prova externa grh-lean (ATKExterno) ficam fora: o build padrão é sem GRH
# e grh-lean é só referência, nunca dependência.
mapfile -t externos < <(sed -n 's/^import \(ATK\..*\)$/\1/p' ATKExterno.lean)
eh_externo() { local t="$1" e; for e in "${externos[@]}"; do [[ "$t" == "$e" ]] && return 0; done; return 1; }
while IFS= read -r -d '' file; do
  target="${file%.lean}"
  target="${target//\//.}"
  if eh_externo "$target"; then printf '%s\t%s\n' "$target" EXTERNO_GRH_FORA >> audit-build/results.tsv; continue; fi
  count=$((count+1))
  echo "BUILD_START $target"
  if lake build "+$target" >"audit-build/$target.log" 2>&1; then
    passed=$((passed+1))
    printf '%s\t%s\n' "$target" COMPILADO >> audit-build/results.tsv
  else
    failed=$((failed+1))
    status=1
    printf '%s\t%s\n' "$target" FALHOU >> audit-build/results.tsv
    cat "audit-build/$target.log"
  fi
done < <(find ATK -type f -name '*.lean' -print0 | sort -z)
for target in ATK ATKExtra; do
  if ! lake build "$target"; then status=1; fi
done
lake env lean ATK/TerminalObligationAudit.lean > audit-build/terminal-axioms.log 2>&1 || status=1
cat audit-build/terminal-axioms.log
echo "BUILD_TOTAL=$count PASS=$passed FAIL=$failed EXIT=$status"
exit "$status"
