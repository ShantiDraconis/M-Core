#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build ATK.LCDU.Pointwise ATK.LCDUTerminalComposition ATK.LCDU.Tests
lake env lean ATK/LCDU/Pointwise.lean
lake env lean ATK/LCDUTerminalComposition.lean
lake env lean ATK/LCDU/Tests.lean
# Historical source is checked separately, not treated as an O3 inhabitant.
lake env lean ../docs/witness-books/2026-12-12/source/W02_FatorIntegrante.lean
echo LCDU_AUXILIARY_BUILD_PASS
echo LCDU_TERMINAL_NOT_ASSERTED
