#!/bin/bash
set -euo pipefail
SHA="${RAILWAY_GIT_COMMIT_SHA:?sem commit}"
mkdir -p /data/lean-raiz
exec 9>/data/lean-raiz/checkout.lock
flock -n 9 || { echo CACHE_LOCKED; exit 1; }
SRC=/data/lean-raiz/src
mkdir -p "$SRC"
cd "$SRC"
[ -d .git ] || git init -q
git -c http.version=HTTP/1.1 fetch -q --depth 1 https://github.com/ShantiDraconis/M-Core "$SHA"
git checkout -q --detach FETCH_HEAD
ALVOS="${MCORE_ALVOS:-MCore.FinalFail.RecoveredClosedFragments}"
ARQS="${MCORE_ARQUIVOS:-lean/MCore/FinalFail/RecoveredClosedFragments.lean}"
key=$(cat lean-toolchain lakefile.lean | sha256sum | cut -d' ' -f1)
root="/data/lean-raiz/$key"
mkdir -p "$root/lake" "$root/cache"
if [ -L .lake ]; then
  ln -sfn "$root/lake" .lake
elif [ -e .lake ]; then
  echo EXISTING_LAKE_PRESERVED; exit 1
else
  ln -s "$root/lake" .lake
fi
export XDG_CACHE_HOME="$root/cache"
lake --version
if [ ! -s lake-manifest.json ] || grep -Eq '"packages"[[:space:]]*:[[:space:]]*\[[[:space:]]*\]' lake-manifest.json || [ ! -d .lake/packages/mathlib ]; then
  timeout 2400 lake update > "$root/update.log" 2>&1 || { tail -50 "$root/update.log"; exit 1; }
fi
# Recheck cache rather than trusting an old marker.
manifest_key=$(sha256sum lake-manifest.json | cut -d' ' -f1)
if [ ! -f "$root/lake/.cache_ok.$manifest_key" ]; then
  timeout 1800 lake exe cache get > "$root/cache.log" 2>&1 || { tail -50 "$root/cache.log"; exit 1; }
  touch "$root/lake/.cache_ok.$manifest_key"
fi
rc=0
lake build $ALVOS > "$root/build.log" 2>&1 || rc=$?
echo "BUILD_RAIZ rc=$rc"
grep -E '^(error|✖)|: error' "$root/build.log" || true
[ "$rc" -eq 0 ] || exit "$rc"
for f in $ARQS; do
  lake env lean "$f" || exit 1
done
echo FIM_RAIZ
