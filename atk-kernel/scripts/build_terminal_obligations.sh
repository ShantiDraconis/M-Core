#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")/.."
echo "COMMIT=$(git rev-parse HEAD)"
cat lean-toolchain
lake env lean --version || exit 1
status=0
for target in ATK ATKExtra ATK.EnunciadosOficiais ATK.FinalRoot ATK.FinalRootClayBeal ATK.ResidualFrontier ATK.ComplementaryDynamics ATK.ComplementaryBounds ATK.ComplementaryRoot ATK.BilateralConvergence ATK.ParameterCertificate ATK.TerminalObligationAudit; do
  echo "BUILD_START $target"
  if lake build "$target"; then echo "BUILD_OK $target"; else echo "BUILD_FAIL $target"; status=1; fi
done
while IFS= read -r -d '' file; do
  target="${file%.lean}"
  target="${target//\//.}"
  echo "BUILD_START $target"
  if lake build "$target"; then echo "BUILD_OK $target"; else echo "BUILD_FAIL $target"; status=1; fi
done < <(find ATK/Terminal -type f -name '*.lean' -print0)
lake env lean ATK/TerminalObligationAudit.lean || status=1
echo "BUILD_EXIT=$status"
exit "$status"
