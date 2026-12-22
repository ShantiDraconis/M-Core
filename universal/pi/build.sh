#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
lake build PiResearch
for module in TailProducers RuptureClosureWitnesses ReconvergenceBridge PiSymmetry UniversalRuptureTensor DiscreteRepresentationRecovery AffineTemporalDynamics UnifiedResidualDynamics PositionalTranslationDynamics UniversalInvariantWitnesses TruncationPrimeOperators DifferentialReconvergence; do
  echo "=== $module ==="
  lake env lean "external/pi/formal/$module.lean"
done
echo "BUILD_PASS; transitive axiom audit still required"
