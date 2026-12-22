#!/usr/bin/env bash
set -Eeuo pipefail
cd "$(dirname "$0")/.."
echo "LCDU_SOURCE=${RAILWAY_GIT_COMMIT_SHA:-unknown}"
lean --version
sha256sum -c gate/PIN.sha256
lake exe cache get
lake build ATK.LCDU.Pointwise ATK.LCDUTerminalComposition ATK.LCDU.Tests
lake env lean ATK/LCDU/Pointwise.lean | tee /tmp/lcdu-pointwise.log
lake env lean ATK/LCDUTerminalComposition.lean | tee /tmp/lcdu-composition.log
lake env lean ATK/LCDU/Tests.lean
lake env lean ../docs/witness-books/2026-12-12/source/W02_FatorIntegrante.lean | tee /tmp/lcdu-w02.log
printf '%s\n' ATK.LCDU.excess_nonneg ATK.LCDU.excess_bound ATK.LCDU.excess_minimal ATK.LCDU.excess_bound_zero ATK.LCDU.balance_absorption >/tmp/lcdu-pointwise.expected
printf '%s\n' ATK.LCDUTerminalComposition.b3 ATK.LCDUTerminalComposition.clay_of_lcdu ATK.LCDUTerminalComposition.clay_official_of_lcdu ATK.LCDUTerminalComposition.not_lcdu_of_not_clay >/tmp/lcdu-composition.expected
printf '%s\n' ShantiDraconis.W02.factor_bound ShantiDraconis.W02.uniform_bound ShantiDraconis.W02.of_enstrophy_balance >/tmp/lcdu-w02.expected
python3 gate/check_gate.py /tmp/lcdu-pointwise.log /tmp/lcdu-pointwise.expected
python3 gate/check_gate.py /tmp/lcdu-composition.log /tmp/lcdu-composition.expected
python3 gate/check_gate.py /tmp/lcdu-w02.log /tmp/lcdu-w02.expected
sha256sum -c gate/PIN.sha256
echo LCDU_AUXILIARY_BUILD_PASS
echo LCDU_TERMINAL_NOT_ASSERTED
