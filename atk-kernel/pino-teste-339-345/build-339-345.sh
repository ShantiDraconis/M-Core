#!/usr/bin/env bash
# Build inteiro do ATKExtra + 62 módulos novos dos PRs #339–#345, no pino (Lean 4.35 / Mathlib 56a0058).
# Uma rodada, aprovada pelo titular em 27/12 20:03 ("Rodar uma vez").
set -uo pipefail
cd /src/atk-kernel
export ELAN_HOME=/opt/elan
export PATH=/opt/elan/bin:$PATH
mountpoint -q /data || exit 31
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -c1-64)
root=/data/lean/$key
test -f "$root/cache-ready" && test -d "$root/lake" || { echo CACHE_AUSENTE; exit 32; }
exec 9>"$root/lock"
flock -n 9 || { echo LOCK_OCUPADO; exit 33; }
if test -L .lake; then :; elif test -e .lake; then mv .lake ".lake.image.$$"; ln -s "$root/lake" .lake; else ln -s "$root/lake" .lake; fi
out="$root/teste-339-345-r2"
mkdir -p "$out"
lean --version
mods=$(sed 's/\r//' /src/atk-kernel/pino-teste-339-345/novos_339_345.txt | tr '\n' ' ')
echo BUILD_INICIO $(date -u +%FT%TZ)
timeout 2700 lake build ATKExtra $mods > "$out/build.log" 2>&1
rc=$?
echo BUILD_RC $rc $(date -u +%FT%TZ)
grep -E "error:" "$out/build.log" | head -80
grep -E "^- ATK" "$out/build.log" | head -60
tail -2 "$out/build.log"
if grep -qE "declaration uses .sorry." "$out/build.log"; then echo SORRY_ENCONTRADO; grep -E "declaration uses .sorry." "$out/build.log" | head -20; fi
lake env lean /src/atk-kernel/pino-teste-339-345/Axiomas339_345.lean 2>&1 | tee "$out/axiomas.log"
echo AXIOMAS_FORA_DO_PADRAO $(grep "depends on axioms" "$out/axiomas.log" | grep -cvE "\[propext, Classical.choice, Quot.sound\]|\[propext, Quot.sound\]|\[propext\]|\[Classical.choice, Quot.sound\]|\[propext, Classical.choice\]")
sha256sum "$out/build.log" "$out/axiomas.log"
echo TESTE_339_345_FIM rc=$rc
