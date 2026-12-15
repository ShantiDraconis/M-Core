#!/bin/sh
set -eu
cd /app/atk-kernel
mkdir -p /data/formal/atk
export LEAN_NUM_THREADS=2
lean --version
lake --version
if [ ! -f lake-manifest.json ]; then lake update; fi
lake exe cache get
echo ATK_CACHE_READY
lake build ATK.BohrLandau ATK.BLProva 2>&1 | tee /data/formal/atk/rh-build.log
# Verify separately: POSIX pipeline above does not preserve lake exit status.
lake build ATK.BohrLandau ATK.BLProva > /data/formal/atk/rh-verify.log 2>&1 || { tail -80 /data/formal/atk/rh-verify.log; exit 1; }
printf 'import ATK.BLProva\n#check ATK.BLProva.bohrLandau\n#print axioms ATK.BLProva.bohrLandau\n' > /data/formal/atk/BohrLandauAudit.lean
lake env lean /data/formal/atk/BohrLandauAudit.lean
echo ATK_RH_ROUTE_BUILD_PASSED
