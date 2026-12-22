#!/usr/bin/env bash
set -euo pipefail

echo "HODGE-GATE: START"
test -f HodgeStructuralCore.lean
test -f HODGE_STRUCTURAL_CORE.md
test -f lakefile.lean
test -f lean-toolchain

if grep -nE '\b(sorry|admit|sorryAx)\b' HodgeStructuralCore.lean; then
  echo "HODGE-GATE: RED | placeholder"
  exit 1
fi

lake update
lake build HodgeStructural

grep -q 'theorem structural_closure' HodgeStructuralCore.lean
grep -q 'HODGE_CONJECTURE=OPEN_MATH' HODGE_STRUCTURAL_CORE.md
grep -q 'CLAY_CLAIM=NOT_ISSUED' HODGE_STRUCTURAL_CORE.md

mkdir -p certificates
{
  echo "CERTIFICATE_TYPE=STRUCTURAL_LOGIC_CERTIFICATE"
  echo "STATE=GREEN"
  echo "COMMIT=$(git rev-parse HEAD)"
  echo "LEAN_TOOLCHAIN=$(cat lean-toolchain)"
  echo "HODGE_CONJECTURE=OPEN_MATH"
  echo "CLAY_CLAIM=NOT_ISSUED"
} > certificates/HODGE_STRUCTURAL_GREEN.txt

echo "HODGE-GATE: GREEN"
