#!/bin/sh
set -eu
cd /app
mkdir -p /data/formal
lean --version > /data/formal/toolchain.txt
if lean atk-kernel/mcnf/formal/LocalObligations.lean > /data/formal/lean.log 2>&1; then
 cat /data/formal/lean.log
 if grep -E 'sorryAx|error:|warning:' /data/formal/lean.log; then exit 1; fi
 sha256sum atk-kernel/mcnf/formal/LocalObligations.lean > /data/formal/source.sha256
 echo LOCAL_FORMAL_CHECK_PASSED
else
 cat /data/formal/lean.log
 exit 1
fi
