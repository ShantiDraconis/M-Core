#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p audit-direct
for module in FinalRootDirect FinalRootDirectV2 DirectConvergence StructuralWitness AxiomaticRoot RouteEmergence ProofFrontier FrontierComposition DependencyNormalization NormalizedWitness IntegralCertificate ConcreteTerminalCertificate; do
  echo "AUDIT_START ATK.$module"
  lake build "ATK.$module" 2>&1 | tee "audit-direct/$module.build.log"
  lake env lean "ATK/$module.lean" 2>&1 | tee "audit-direct/$module.axioms.log"
  if grep -E 'sorryAx|declaration uses .sorry.' "audit-direct/$module.axioms.log"; then
    echo "AUDIT_REJECT $module"
    exit 1
  fi
  echo "AUDIT_COMPILED $module"
done
echo "AUDIT_BUILD_PASS: inspect all transitive axioms and target fidelity before certification"
