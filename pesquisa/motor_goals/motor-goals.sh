#!/bin/bash
# Motor de formalização sobre os goals do Lean, no pino do atk-kernel (Railway mcore-lean-audit).
# Mesmo cache da Mathlib do volume /data que audit-full.sh. Sem IA externa, sem API.
# A imagem (Dockerfile.direct-audit) só copia atk-kernel/: rodar pelo comando de início
#   bash -c 'S=/data/motor-src; mkdir -p $S; cd $S; [ -d .git ] || git init -q;
#            git -c http.version=HTTP/1.1 fetch -q --depth 1 https://github.com/ShantiDraconis/M-Core $RAILWAY_GIT_COMMIT_SHA;
#            git checkout -q --detach FETCH_HEAD; M=$S/pesquisa/motor_goals bash $S/pesquisa/motor_goals/motor-goals.sh'
# Compila o fecho dos alvos, o motor (pesquisa/motor_goals/MotorCore.lean), roda os lotes e imprime
# os JSON de resultado (gzip+base64 em blocos) no log. Os módulos que importam a prova externa (GRH)
# ficam fora do fecho, e o motor recusa qualquer prova que dependa de módulo fora de Lean/Mathlib/ATK.
set -uo pipefail
cd /src/atk-kernel
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
mountpoint -q /data || { echo PERSISTENT_VOLUME_REQUIRED; exit 1; }
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -d' ' -f1)
root="/data/lean/$key"
mkdir -p "$root/lake" "$root/motor"
exec 9>"$root/lock"
flock -n 9 || { echo CACHE_LOCKED; exit 1; }
if [ ! -L .lake ]; then
  if [ -d .lake ]; then cp -an .lake/. "$root/lake/"; mv .lake ".lake.image.$$"; fi
  ln -s "$root/lake" .lake
fi
echo "INICIO $(date -u +%FT%TZ) commit=${RAILWAY_GIT_COMMIT_SHA:-desconhecido}"
lean --version; lake --version
if [ ! -f "$root/cache-ready" ]; then lake exe cache get && touch "$root/cache-ready"; fi
( while sleep 120; do echo "HEARTBEAT $(date -u +%FT%TZ)"; done ) & hb=$!
trap 'kill $hb 2>/dev/null || true' EXIT
M=${M:-/src/pesquisa/motor_goals}; OUT="$root/motor"
emit() {
  local tag=$1 f=$2
  echo "===${tag}_SHA256 $(sha256sum "$f" | cut -d' ' -f1) bytes=$(wc -c < "$f")"
  gzip -9c "$f" | base64 -w0 | fold -w 3000 | awk -v t="$tag" '{printf "===%s_PARTE %05d %s\n", t, NR, $0}'
  echo "===${tag}_FIM"
}
# fecho dos alvos (sem módulos que importem GRH/Main)
python3 -I "$M/fecho_pino.py" "$M/alvos.txt" "$M/alvos2.txt" > "$OUT/fecho.txt"
echo "FECHO $(wc -l < "$OUT/fecho.txt")"
t0=$(date +%s)
lake build $(tr '\n' ' ' < "$OUT/fecho.txt") > "$OUT/build.log" 2>&1; rc=$?
echo "BUILD_FECHO rc=$rc segundos=$(( $(date +%s) - t0 ))"
grep -E "^(error|✖)" "$OUT/build.log" | head -20
mkdir -p "$OUT/olean"
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$LP" lean --root="$M" -o "$OUT/olean/MotorCore.olean" "$M/MotorCore.lean" > "$OUT/motor_build.log" 2>&1
echo "MOTOR_BUILD rc=$?"; head -20 "$OUT/motor_build.log"
for lote in 1 2 3; do
  sfx=""; [ $lote = 2 ] && sfx=2; [ $lote = 3 ] && sfx=3
  python3 -I "$M/gerar_run.py" "$OUT/fecho.txt" "$M/alvos$sfx.txt" "$OUT/resultado$sfx.json" $lote > "$OUT/Run$lote.lean"
  t1=$(date +%s)
  LEAN_PATH="$LP:$OUT/olean" lean "$OUT/Run$lote.lean" > "$OUT/run$lote.log" 2>&1
  echo "LOTE$lote rc=$? segundos=$(( $(date +%s) - t1 ))"; tail -40 "$OUT/run$lote.log"
  [ -f "$OUT/resultado$sfx.json" ] && emit "RESULTADO$lote" "$OUT/resultado$sfx.json"
done
echo "FIM $(date -u +%FT%TZ)"
