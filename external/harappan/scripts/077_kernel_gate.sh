#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../formal"
lake build 2>&1 | tee build.log
lake env lean Harappan/AuditAll.lean 2>&1 | tee axioms.log
if grep -E 'sorryAx|uses .sorry.|declaration uses' build.log axioms.log; then exit 1; fi
python3 ../scripts/078_validate_axioms.py axioms.log
echo KERNEL_GATE_PASS
