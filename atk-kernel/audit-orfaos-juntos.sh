#!/bin/bash
# Confere que os módulos órfãos que compilaram sozinhos importam juntos com ATK, ATKExtra,
# ATKClosureAudit e FINAL_ROOT. Remove, um de cada vez, o módulo cujo import colide e repete.
set -uo pipefail
cd /src/atk-kernel
key=$(sha256sum lean-toolchain lake-manifest.json | sha256sum | cut -d' ' -f1)
root="/data/lean/$key"
exec 9>"$root/lock"; flock -n 9 || { echo CACHE_LOCKED; exit 1; }
[ -L .lake ] || { rm -rf .lake; ln -s "$root/lake" .lake; }
echo "INICIO_JUNTOS $(date -u +%FT%TZ) commit=${RAILWAY_GIT_COMMIT_SHA:-desconhecido}"
cp audits/orfaos_compilados_20261224.txt "$root/full/juntos_lista.txt"
for i in $(seq 1 12); do
  { echo "import ATK"; echo "import ATKExtra"; echo "import ATKClosureAudit"; echo "import FINAL_ROOT"
    while read -r m; do [ -n "$m" ] && echo "import $m"; done < "$root/full/juntos_lista.txt"
    echo "#eval IO.println \"JUNTOS_OK\""; } > "$root/full/juntos.lean"
  out=$(lake env lean "$root/full/juntos.lean" 2>&1); rc=$?
  if [ $rc -eq 0 ]; then echo "JUNTOS_OK iteracao=$i modulos=$(wc -l < "$root/full/juntos_lista.txt")"; break; fi
  bad=$(echo "$out" | grep -oP "import \K\S+(?= failed)" | head -1)
  echo "COLISAO iteracao=$i modulo=$bad :: $(echo "$out" | grep -m1 error | cut -c1-400)"
  [ -z "$bad" ] && { echo "$out" | tail -20; break; }
  grep -vx "$bad" "$root/full/juntos_lista.txt" > "$root/full/l.tmp"; mv "$root/full/l.tmp" "$root/full/juntos_lista.txt"
done
echo "LISTA_FINAL $(tr '\n' ' ' < "$root/full/juntos_lista.txt")"
echo "FIM_JUNTOS $(date -u +%FT%TZ)"
