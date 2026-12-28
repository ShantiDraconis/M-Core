#!/usr/bin/env bash
# Pino 4.35: Hipoteses (pid2/pid5 em n = 7), RaizesReplay20261228 e, sem custo extra, o reparo do #342.
# NAO executar sem autorizacao do titular (rodada paga no Railway).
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
out="$root/raizes-20261228"
mkdir -p "$out"
lean --version
timeout 2700 lake build ATKExtra ATK.RaizesReplay20261228 > "$out/build.log" 2>&1
rc=$?
echo BUILD_RC $rc
grep -E "error:" "$out/build.log" | head -40
lake env lean /src/atk-kernel/pino-raizes-20261228/Axiomas.lean 2>&1 | tee "$out/axiomas.log"
echo AXIOMAS_FORA_DO_PADRAO $(grep "depends on axioms" "$out/axiomas.log" | grep -cv "\[propext, Classical.choice, Quot.sound\]")
sha256sum "$out/build.log" "$out/axiomas.log"
echo RAIZES_FIM rc=$rc
