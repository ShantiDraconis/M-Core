#!/bin/bash
set -o pipefail
cd /src/atk-kernel
mkdir -p /tmp/atk-audit
export LEAN_NUM_THREADS=2
lean --version && lake --version && python3 --version || exit 1
lake exe cache get || exit 1
failed=0
for m in ArithmeticClosure LogarithmicLoss DiscreteLoss MC04Audit XiTP ClosureLinks UnifiedPolarity ResidualResolution UniversalResolution ResiduosExatos ConflictResolution EvidenciaCertificados SpectralCoexistence SpectralResidualLimit Obstrucoes ObstrucoesNSYM ResiduoYM PonteNS ZeroInfinityDuality CompressionFoundation SymmetricDissipation RiemannConcrete NecessidadeRH RHCaptureAsymptotic CadeiaCompleta TerminalWitnesses TerminalFoundation; do
  echo "START $m"
  if lake build ATK.$m 2>&1 | tee /tmp/atk-audit/$m.log; then
    echo "BUILD_OK $m"
    if lake env lean ATK/$m.lean 2>&1 | tee /tmp/atk-audit/$m.audit.log && ! grep -q sorryAx /tmp/atk-audit/$m.audit.log; then echo "SOURCE_CHECK_OK $m"; else failed=1; echo "AUDIT_FAILED $m"; fi
  else failed=1; echo "BUILD_FAILED $m"; fi
done
if lake build ATKClosureAudit; then echo INTEGRATED_BUILD_OK; else failed=1; echo INTEGRATED_BUILD_FAILED; fi
exit "$failed"
