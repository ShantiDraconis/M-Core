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
run_dir=$(mktemp -d "$root/run.XXXXXXXX")
git rev-parse HEAD > "$run_dir/commit.txt"
cp lean-toolchain lake-manifest.json "$run_dir/"
printf '%s\n' "$ALVOS" > "$run_dir/targets.txt"
rc=0
lake build $ALVOS > "$run_dir/build.log" 2>&1 || rc=$?
printf '%s\n' "$rc" > "$run_dir/build.exit"
echo "EVIDENCE_DIR=$run_dir"
grep -E '^(error|✖)|: error' "$run_dir/build.log" || true
audit_rc=0
if [ "$rc" -eq 0 ]; then
  for f in $ARQS; do
    lake env lean "$f" >> "$run_dir/kernel.log" 2>&1 || audit_rc=$?
  done
  printf '%s\n' "$audit_rc" > "$run_dir/kernel.exit"
  echo "KERNEL_EXIT=$audit_rc"
else
  printf '%s\n' SKIPPED > "$run_dir/kernel.exit"
  echo KERNEL_SKIPPED_BUILD_FAILED
fi
flock -u 9
inventory_rc=0
MCORE_REPO_DIR="$SRC" MCORE_BASELINE_LOG="$run_dir/build.log" python3 "$SRC/scripts/job0.py" || inventory_rc=$?
echo "BUILD_EXIT=$rc"
echo "INVENTORY_EXIT=$inventory_rc"
[ "$inventory_rc" -eq 0 ] || exit "$inventory_rc"
[ "$rc" -eq 0 ] || exit "$rc"
[ "$audit_rc" -eq 0 ] || exit "$audit_rc"
echo FIM_RAIZ
