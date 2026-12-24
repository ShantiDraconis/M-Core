#!/bin/bash
# Confere que os módulos órfãos que compilaram sozinhos importam juntos com ATK, ATKExtra,
# ATKClosureAudit e FINAL_ROOT (sem nome duplicado), usando os .olean do volume /data.
set -uo pipefail
cd /src/atk-kernel
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -d' ' -f1)
root="/data/lean/$key"
exec 9>"$root/lock"; flock -n 9 || { echo CACHE_LOCKED; exit 1; }
[ -L .lake ] || { rm -rf .lake; ln -s "$root/lake" .lake; }
echo "INICIO_JUNTOS $(date -u +%FT%TZ) commit=${RAILWAY_GIT_COMMIT_SHA:-desconhecido}"
{ echo "import ATK"; echo "import ATKExtra"; echo "import ATKClosureAudit"; echo "import FINAL_ROOT"
  while read -r m; do [ -n "$m" ] && echo "import $m"; done < audits/orfaos_compilados_20261224.txt
  echo "#eval IO.println \"JUNTOS_OK\""; } > "$root/full/juntos.lean"
lake env lean "$root/full/juntos.lean" 2>&1 | tail -30; echo "JUNTOS rc=${PIPESTATUS[0]}"
echo "FIM_JUNTOS $(date -u +%FT%TZ)"
