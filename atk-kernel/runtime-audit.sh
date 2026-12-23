#!/bin/bash
set -euo pipefail
cd /src/atk-kernel
export LEAN_NUM_THREADS=2
# Fail closed rather than silently using ephemeral storage.
mountpoint -q /data || { echo PERSISTENT_VOLUME_REQUIRED; exit 1; }
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -d' ' -f1)
root="/data/lean/$key"
mkdir -p "$root/lake" "$root/audit"
exec 9>"$root/lock"
flock -n 9 || { echo CACHE_LOCKED; exit 1; }
if [ ! -L .lake ]; then
  if [ -d .lake ]; then cp -an .lake/. "$root/lake/"; mv .lake ".lake.image.$$"; fi
  ln -s "$root/lake" .lake
fi
[ "$(readlink -f .lake)" = "$root/lake" ] || exit 1
lean --version
lake --version
if [ ! -f "$root/cache-ready" ]; then
  lake exe cache get
  touch "$root/cache-ready"
fi
heartbeat() {
  while sleep 60; do
    echo "HEARTBEAT $(date -u +%FT%TZ)"
    ps -eo pid,etime,pcpu,rss,comm --sort=-rss | head -12 || true
  done
}
heartbeat &
hb=$!
trap 'kill "$hb" 2>/dev/null || true' EXIT
failed=0
for m in ArithmeticClosure LogarithmicLoss DiscreteLoss MC04Audit XiTP ClosureLinks UnifiedPolarity ResidualResolution UniversalResolution ResiduosExatos ConflictResolution EvidenciaCertificados SpectralCoexistence SpectralResidualLimit Obstrucoes ObstrucoesNSYM ResiduoYM PonteNS ZeroInfinityDuality CompressionFoundation SymmetricDissipation RiemannConcrete NecessidadeRH RHCaptureAsymptotic CadeiaCompleta TerminalWitnesses TerminalFoundation Closure/WeightedContraction ContracaoDN ContracaoMultiescala ProducerAnalytic ProdutorO1Burnol Intersections/ResidualTransportLemmas QuantitativeClosure RHSU219 ProdutorO1 FinalRootSpec; do
  echo "START $m"
  mkdir -p "$(dirname "$root/audit/$m")"
  target="${m//\//.}"
  state=BUILD_FAILED
  if lake -v build "ATK.$target" 2>&1 | tee "$root/audit/$m.build.log"; then
    # Conservative fingerprint includes all local Lean sources and dependency lock.
    fingerprint=$( { find ATK -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum; sha256sum lean-toolchain lake-manifest.json lakefile.toml "$0"; } | sha256sum | cut -d' ' -f1)
    if [ -f "$root/audit/$m.$fingerprint.source-ok" ]; then
      state=SOURCE_CHECK_CACHED
    elif lake env lean "ATK/$m.lean" 2>&1 | tee "$root/audit/$m.source.log" && ! grep -q sorryAx "$root/audit/$m.source.log"; then
      touch "$root/audit/$m.$fingerprint.source-ok"
      state=SOURCE_CHECK_OK
    else
      state=SOURCE_CHECK_FAILED
    fi
  fi
  case "$state" in SOURCE_CHECK_OK|SOURCE_CHECK_CACHED) ;; *) failed=1;; esac
  python3 - "$root/audit/$m.json" "$m" "$state" <<'PY'
import json,sys,os,datetime
p,m,s=sys.argv[1:]
with open(p+'.tmp','w') as f:
    json.dump(dict(module=m,state=s,terminal_certified=False,axiom_audit_complete=False,timestamp=datetime.datetime.now(datetime.timezone.utc).isoformat()),f)
os.replace(p+'.tmp',p)
PY
  echo "$state $m"
done
if lake -v build ATKClosureAudit; then echo INTEGRATED_BUILD_OK; else failed=1; echo INTEGRATED_BUILD_FAILED; fi
exit "$failed"
