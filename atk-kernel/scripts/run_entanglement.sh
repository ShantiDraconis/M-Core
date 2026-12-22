#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p audit-build
git rev-parse HEAD | tee audit-build/entanglement-commit.txt
lake build +ATK.UniversalNonCircularity +ATK.TerminalObligationAudit 2>&1 | tee audit-build/entanglement-build.log
python3 scripts/terminal_convergence.py
