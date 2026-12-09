#!/bin/sh
set -eu
cd /app/atk-kernel
mkdir -p /data/formal/atk
export LEAN_NUM_THREADS=2
lean --version
if [ ! -f lake-manifest.json ]; then lake update; fi
lake exe cache get
lake build ATK.Indeterminacy ATK.IAlgebra ATK.IPortadores ATK.IPortadoresMenores ATK.IMathPonte ATK.Compilador ATK.CookLevinNP ATK.CookLevinReducao ATK.LigacaoPNP ATK.LinhasNovasII ATK.PemPpoly ATK.TranscodificadoresFC > /data/formal/atk/universal-build.log 2>&1 || { tail -80 /data/formal/atk/universal-build.log; exit 1; }
tail -20 /data/formal/atk/universal-build.log
echo ATK_UNIVERSAL_FOUNDATIONS_BUILD_PASSED

# Build each additional dependency closure independently; preserve failures.
for target in ATK.Compilador ATK.CookLevinNP ATK.CookLevinReducao ATK.LigacaoPNP ATK.LinhasNovasII ATK.PemPpoly ATK.TranscodificadoresFC; do
  if lake build "$target" > "/data/formal/atk/$target.log" 2>&1; then
    echo "ATK_DEPENDENCY_PASS $target"
  else
    echo "ATK_DEPENDENCY_BLOCKED $target"
    tail -20 "/data/formal/atk/$target.log"
  fi
done
