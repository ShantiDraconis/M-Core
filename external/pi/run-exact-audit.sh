#!/bin/bash
set -eu
lean --version
lake update
lake exe cache get
export LEAN_PATH="external/pi/formal:$(lake env printenv LEAN_PATH)"
failed=0
for m in PiMultiBalance ResidualAttack ResidualFoundations PiExactLinkage PiIntervalLinkage PiExtendedPrefixCertificate PiPositionalReturns PiScale PiScaleBounds PiEnergyDyad PiHaarReconvergence PiRunningEnvelope PiFibonacciTransport UniversalTailControls TailExactWitnesses TruncationPrimeOperators DifferentialReconvergence PositionalTranslationDynamics UnifiedResidualDynamics UniversalRuptureTensor DiscreteRepresentationRecovery AffineTemporalDynamics UniversalInvariantWitnesses TailProducers RuptureClosureWitnesses ReconvergenceBridge PiSymmetry PiWindow312M PiReturnDifferential PiTailClosure PiInteractionClosure TailPeriodicControl TailFiniteInfinite PiOrbitTransport PiAsymptoticClosure; do
  echo "AUDIT_BEGIN $m"
  if lean -o "external/pi/formal/$m.olean" "external/pi/formal/$m.lean" > "/tmp/$m.audit" 2>&1 && ! grep -E "sorryAx|declaration uses .sorry." "/tmp/$m.audit"; then
    cat "/tmp/$m.audit"
    echo "MODULE_PASS $m"
  else
    cat "/tmp/$m.audit"
    echo "MODULE_FAIL $m"
    failed=1
  fi
done
if lean external/pi/formal/PiExistingAudit.lean; then echo EXISTING_AXIOM_AUDIT_PASS; else failed=1; fi
if lean external/pi/formal/PiPrefixCertificate.lean; then echo PREFIX_AXIOM_AUDIT_PASS; else failed=1; fi
exit "$failed"
