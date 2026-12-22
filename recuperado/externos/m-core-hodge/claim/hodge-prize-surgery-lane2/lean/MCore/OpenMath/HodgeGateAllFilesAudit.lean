import MCore.OpenMath.FinalFailSurgery
import MCore.OpenMath.HodgeClaimDynamics
import MCore.OpenMath.HodgeClaimHarness
import MCore.OpenMath.HodgeCriticalClosure
import MCore.OpenMath.HodgeDualLaneFinalFail
import MCore.OpenMath.HodgeFinalCertificateChain
import MCore.OpenMath.HodgePrizePayloadDecomposition
import MCore.OpenMath.HodgePrizeSurgeryLane2
import MCore.OpenMath.HodgeStructuralFinalCertificate
import MCore.OpenMath.HodgeFastExternalRoute
import MCore.OpenMath.HodgeG21RouteMap

namespace MCore

/-- Aggregate compile/audit target for the entire active Hodge gate.
This file introduces no mathematical payload; importing it forces all live gate
modules to elaborate together in one Lean invocation. -/
def HODGE_GATE_ALL_FILES_AUDIT : Bool := true

#check HodgeStructuralMinimalCut
#check HodgePrizeGeometryCore
#check HodgePrizeClassCore
#check HodgeRationalCohomologyOperations
#check HodgeFiniteSpanCompleteness
#check HodgeFiniteWitnessSeparator
#check HodgeConcreteRefutationBundle
#check HodgeConcreteExternalInput
#check HodgeRouteBoundary
#check HodgeScientificFinalRoot
#check HodgeScientificFinalProof
#check HodgeScientificExternalCertificate

#print axioms finiteSpanEval_sound
#print axioms finiteWitnessSeparator_proves_notAlgebraic
#print axioms concreteBundlePrizeConstruction
#print axioms concreteBundleScientificExternal
#print axioms concreteInputScientificExternal
#print axioms negative_formulation_closes
#print axioms hodge_only_live_route_is_positive_producer
#print axioms claim_test_no_simultaneous_survivors
#print axioms scientific_external_rejects_both_false

end MCore
