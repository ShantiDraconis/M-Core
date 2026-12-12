#!/bin/sh
# Kernel gate: build atk-kernel under the current pin and audit axioms, as atk-kernel.yml does.
# Decides at once: every ATK theorem under Mathlib 56a00585, Mordell-Weil, ATK/Terminal/RH (O1 with
# grh-lean) and ATK/FinalRootSpec. Exit code 0 only if check_axioms.py certifies every expected theorem.
set -u
cd "$(dirname "$0")/.."
mkdir -p reports
echo "== source: $(cat ../.git/HEAD 2>/dev/null || echo unknown)"
lean --version | tee reports/toolchain.txt
lake exe cache get || (lake update && lake exe cache get)
lake build 2>&1 | tee reports/build.log | tail -60
ls ATK/*.lean ATK/Conditional/*.lean ATK/Terminal/*.lean ATK/Cert/*.lean ATK/ZeroClasses/*.lean 2>/dev/null \
  | xargs -P "$(nproc)" -I{} sh -c 'f="{}"; m=${f#ATK/}; m=${m%.lean}; m=$(printf "%s" "$m" | tr "/" "_"); if lake env lean "$f" > "reports/audit_${m}.log" 2>&1; then echo "$f OK"; else echo "$f FAIL"; fi' \
  > reports/file_status.unsorted
sort reports/file_status.unsorted > reports/file_status.txt
echo "== files OK: $(grep -c ' OK$' reports/file_status.txt)  FAIL: $(grep -c ' FAIL$' reports/file_status.txt)"
grep ' FAIL$' reports/file_status.txt | head -80
for m in Terminal_RH MordellWeilGeral FinalRootSpec; do
  echo "== $m"; grep -h "depends on axioms\|does not depend\|error" "reports/audit_${m}.log" 2>/dev/null | head -20
done
python3 scripts/check_axioms.py; code=$?
head -120 reports/report.md 2>/dev/null
echo "KERNEL_GATE_EXIT=$code"
sleep 10
exit $code
