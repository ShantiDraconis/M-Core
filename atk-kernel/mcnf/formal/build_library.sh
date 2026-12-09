#!/bin/sh
set -eu
cd /app
mkdir -p /data/formal
export LEAN_NUM_THREADS=2
if [ ! -f lake-manifest.json ]; then
  lake update > /data/formal/lake-update.log 2>&1 || { tail -60 /data/formal/lake-update.log; exit 1; }
fi
lake exe cache get > /data/formal/mathlib-cache.log 2>&1 || { tail -60 /data/formal/mathlib-cache.log; exit 1; }
echo MATHLIB_CACHE_READY
if lake build > /data/formal/lake-build.log 2>&1; then
  tail -30 /data/formal/lake-build.log
  echo LIBRARY_BUILD_PASSED
else
  tail -80 /data/formal/lake-build.log
  echo LIBRARY_BUILD_FAILED
  exit 1
fi
