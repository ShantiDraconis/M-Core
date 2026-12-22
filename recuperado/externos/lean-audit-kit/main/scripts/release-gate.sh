#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

chmod +x "$ROOT/scripts/lean-audit.sh" "$ROOT/scripts/test-fixtures.sh" "$ROOT/scripts/kernel-audit.sh"

"$ROOT/scripts/test-fixtures.sh"

echo "RELEASE_GATE: GREEN | source hygiene fixtures"

set +e
"$ROOT/scripts/kernel-audit.sh" "$ROOT"
kernel_rc=$?
set -e

case "$kernel_rc" in
  0)
    echo "RELEASE_GATE: GREEN | kernel/build audit"
    ;;
  4|5)
    echo "RELEASE_GATE: BUILD_PENDING | kernel/build audit not configured for this repo"
    ;;
  *)
    echo "RELEASE_GATE: RED | kernel/build audit failed"
    exit "$kernel_rc"
    ;;
esac

echo "RELEASE_GATE: SOURCE_READY | pre-release gates completed"
