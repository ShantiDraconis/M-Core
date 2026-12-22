#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
git rev-parse HEAD
cat lean-toolchain
lake env lean --version
if [[ "${CLEAN_BUILD:-0}" == 1 ]]; then lake clean; fi
mkdir -p audit-build
status=0
count=0
passed=0
failed=0
: > audit-build/results.tsv
while IFS= read -r -d '' file; do
  target="${file%.lean}"
  target="${target//\//.}"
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
for target in ATK ATKExtra ATKExterno; do
  if ! lake build "$target"; then status=1; fi
done
lake env lean ATK/TerminalObligationAudit.lean > audit-build/terminal-axioms.log 2>&1 || status=1
cat audit-build/terminal-axioms.log
echo "BUILD_TOTAL=$count PASS=$passed FAIL=$failed EXIT=$status"
exit "$status"
