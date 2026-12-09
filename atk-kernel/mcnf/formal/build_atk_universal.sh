#!/bin/sh
set -eu
cd /app/atk-kernel
mkdir -p /data/formal/atk
export LEAN_NUM_THREADS=2
lean --version
if [ ! -f lake-manifest.json ]; then lake update; fi
lake exe cache get
lake build ATK.Indeterminacy ATK.IAlgebra ATK.IPortadores ATK.IPortadoresMenores ATK.IMathPonte > /data/formal/atk/universal-build.log 2>&1 || { tail -80 /data/formal/atk/universal-build.log; exit 1; }
tail -20 /data/formal/atk/universal-build.log
echo ATK_UNIVERSAL_FOUNDATIONS_BUILD_PASSED

# Build each additional dependency closure independently; preserve failures.
for target in ATK.ComposicaoTM2 ATK.IntegracaoFCPNP ATK.CookLevinLacos ATK.CircuitoCamadas ATK.Conditional.PvsNP ATK.LinhasNovas ATK.ModeloPNP ATK.SATemNP ATK.CookLevinBase ATK.CookLevinTableau ATK.Fragmentos ATK.Compilador ATK.CookLevinGerador ATK.CookLevinNP ATK.CookLevinReducao ATK.LigacaoPNP ATK.LinhasNovasII ATK.PemPpoly ATK.TranscodificadoresFC; do
  if lake build "$target" > "/data/formal/atk/$target.log" 2>&1; then
    echo "ATK_DEPENDENCY_PASS $target"
  else
    echo "ATK_DEPENDENCY_BLOCKED $target"
    tail -20 "/data/formal/atk/$target.log"
  fi
done

if lake env lean mcnf/formal/P04Pilot.lean > /data/formal/atk/p04-pilot.log 2>&1; then
  cat /data/formal/atk/p04-pilot.log
  echo P04_FIRST_TYPE_EXTRACTED
else
  cat /data/formal/atk/p04-pilot.log
  echo P04_FIRST_TYPE_BLOCKED
fi

if grep -q P04_FIRST_TYPE_BLOCKED /data/formal/atk/p04-pilot.log; then exit 1; fi
if lake env lean mcnf/formal/P04Group01.lean > /data/formal/atk/p04-group01.log 2>&1; then
 cat /data/formal/atk/p04-group01.log
 echo P04_GROUP01_EXTRACTED
else
 cat /data/formal/atk/p04-group01.log
 echo P04_GROUP01_BLOCKED
fi
