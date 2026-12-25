import MCore.Real.P01RecoveredTerminalParameters
import MCore.Real.P01ConstructionGapClosure
import MCore.Real.PNPMaterialVerifierFrontier
import MCore.Real.EncodedFinalProof
import MCore.Real.MinimalFinalExternal
import MCore.Real.PNPDiscovery.BarrierPressure

namespace MCore.Real.P01ReusedWitnessParameters
open P01RecoveredTerminalParameters

def bridge : CanonicalSATVerifier.VerifierToCanonicalNTMBridge :=
  { realization := satInNP }

theorem bridgeConsumer :
    CanonicalSATBoundary.SATInNPGap CanonicalCircuitBits.circuitBitEncoding :=
  CanonicalSATVerifier.operational_bridge_closes_sat_in_np bridge

def closureData : P01ConstructionGapClosure.P01ClosureData :=
  { construction := construction }

theorem closureDataConsumer : CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  closureData.closes

def remainingVerifier : CanonicalFinalExternal.P01RemainingVerifier :=
  core.toVerifierPhase

theorem remainingVerifierConsumer : P01FinalCertificate.P01ConstructionGap :=
  CanonicalFinalExternal.p01Construction_of_verifier remainingVerifier

theorem materialVerifier : PNPMaterialVerifierFrontier.CanonicalVerifierMinCut :=
  mechanicalGap

theorem materialVerifierConsumer : P01FinalCertificate.P01ConstructionGap :=
  PNPMaterialVerifierFrontier.verifier_min_cut_closes_p01 materialVerifier

theorem encodedNP : EncodedFinalProof.EncodedSATInNP :=
  EncodedFinalProof.encodedSATInNP_of_P01 construction

theorem encodedNPConsumer (h : EncodedFinalProof.EncodedSATLowerBoundCertificate) :
    EncodedFinalProof.EncodedMachinePneqNP :=
  EncodedFinalProof.encoded_sat_boundary_implies_separation encodedNP h

theorem physicalGap : PNPDiscovery.SATInNPPhysicalGap :=
  ⟨construction⟩
theorem physicalGapConsumer :
    CanonicalFinalProof.InNP (CanonicalSATBoundary.SATBits CanonicalCircuitBits.circuitBitEncoding) :=
  PNPDiscovery.physical_gap_to_sat_in_np physicalGap

#print axioms bridge
#print axioms bridgeConsumer
#print axioms closureData
#print axioms closureDataConsumer
#print axioms remainingVerifier
#print axioms remainingVerifierConsumer
#print axioms materialVerifier
#print axioms materialVerifierConsumer
#print axioms encodedNP
#print axioms encodedNPConsumer
#print axioms physicalGap
#print axioms physicalGapConsumer
end MCore.Real.P01ReusedWitnessParameters
