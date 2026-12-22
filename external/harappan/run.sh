#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/079_test_audit.py
cd formal
command -v elan
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake --version
cd ..
bash scripts/077_kernel_gate.sh
