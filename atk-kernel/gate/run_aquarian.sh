#!/usr/bin/env bash
set -euo pipefail
cd /src/atk-kernel
sha256sum --quiet -c gate/PIN.sha256
echo "AQUARIAN_SOURCE=${RAILWAY_GIT_COMMIT_SHA:-unknown}"
test "${RAILWAY_GIT_COMMIT_SHA:-}" = "${TARGET_SHA:?}"
lean --version
lake exe cache get
sha256sum --quiet -c gate/PIN.sha256
lake env lean /src/lean/AquarianTransport.lean | tee /tmp/aquarian-audit.log
python3 gate/check_gate.py /tmp/aquarian-audit.log gate/expected_aquarian.txt
echo AQUARIAN_PASS
