import MCore.Real.P02G21G22Attack
import MCore.Real.P02UniversalFailureAlgebra
import MCore.Real.P02TotalCandidateFailureMinCut
import MCore.Real.P02TwoSidedOrientation
import MCore.Real.PNPMaterialInhabitant
import MCore.Real.P02UniversalFailureMinCut
import MCore.Real.CanonicalFinalExternal
import MCore.Real.MinimalFinalExternal
import MCore.Real.P01FastPathAttack

namespace MCore.Real.CanonicalSATWitnessGroups
open CanonicalFinalProof CanonicalCircuitBits CanonicalSATBoundary

-- This is one remaining mathematical proposition, not a proof of it.
abbrev Pivot : Prop := ¬ InP (SATBits circuitBitEncoding)

theorem g21_iff_pivot : P02G21G22Attack.G21Pointwise ↔ Pivot :=
  P02G21G22Attack.g21_pointwise_iff_p02_target.trans
    P02TerminalFrontier.p02_target_iff_sat_not_in_p
theorem g22_iff_pivot : P02G21G22Attack.G22Contradiction ↔ Pivot :=
  P02G21G22Attack.g22_contradiction_iff_not_in_p
theorem totality_iff_pivot : P02UniversalFailureAlgebra.TotalityOrSemanticCounterexample ↔ Pivot :=
  P02UniversalFailureAlgebra.g21_iff_totality_or_semantic_counterexample.symm.trans
    g21_iff_pivot
theorem target_iff_pivot : P02TerminalFrontier.P02Target ↔ Pivot :=
  P02TerminalFrontier.p02_target_iff_sat_not_in_p
theorem universal_iff_pivot :
    UniversalFailure P02TwoSidedOrientation.CanonicalSAT ↔ Pivot :=
  universal_failure_iff_not_in_p

theorem total_producer_iff_pivot :
    Nonempty P02TotalCandidateFailureMinCut.TotalSemanticFailureProducer ↔ Pivot :=
  P02TotalCandidateFailureMinCut.totalSemanticFailureProducer_iff_universalFailure.trans
    universal_failure_iff_not_in_p

theorem material_iff_pivot : PNPMaterialInhabitant.MaterialAprioriBoundPNP ↔ Pivot := by
  constructor
  · rintro ⟨w⟩
    exact w.not_in_p
  · exact PNPMaterialInhabitant.material_with_np

theorem operational_iff_pivot : PNPMaterialInhabitant.OperationalMaterialEndpointPNP ↔ Pivot :=
  PNPMaterialInhabitant.material_iff_operational.symm.trans material_iff_pivot

theorem material_type_iff_pivot : Nonempty PNPMaterialInhabitant.MaterialInhabitantPNP ↔ Pivot :=
  material_iff_pivot

theorem pair_iff_pivot : Nonempty P02TerminalFrontier.PNPFinalPair ↔ Pivot := by
  constructor
  · rintro ⟨C⟩
    exact target_iff_pivot.mp C.p02
  · intro h
    exact ⟨⟨P02TerminalFrontier.satInNP_parameter_closed, target_iff_pivot.mpr h⟩⟩

theorem counterexample_producer_iff_pivot :
    Nonempty P02UniversalFailureMinCut.UniversalCounterexampleProducer ↔ Pivot :=
  P02UniversalFailureMinCut.producer_iff_universal_failure.trans
    universal_failure_iff_not_in_p

theorem failure_generator_iff_pivot :
    Nonempty (FailProofAllGaps.FailureGenerator (SATBits circuitBitEncoding)) ↔ Pivot :=
  FailProofAllGaps.failure_generator_iff_universal_failure.trans
    universal_failure_iff_not_in_p

theorem external_certificate_iff_pivot :
    Nonempty CanonicalFinalExternal.FinalExternalCertificate ↔ Pivot := by
  constructor
  · rintro ⟨C⟩
    exact failure_generator_iff_pivot.mp ⟨C.failGenerator⟩
  · intro h
    rcases failure_generator_iff_pivot.mpr h with ⟨G⟩
    exact ⟨⟨P02TerminalFrontier.satInNP_parameter_closed, G⟩⟩

#print axioms counterexample_producer_iff_pivot
#print axioms failure_generator_iff_pivot
#print axioms external_certificate_iff_pivot

theorem minimal_certificate_iff_pivot :
    Nonempty CanonicalFinalExternal.MinimalFinalExternalCertificate ↔ Pivot := by
  constructor
  · rintro ⟨C⟩
    exact g21_iff_pivot.mp C.g21
  · intro h
    exact ⟨⟨CanonicalFinalExternal.remaining_verifier_closed, g21_iff_pivot.mpr h⟩⟩

#print axioms minimal_certificate_iff_pivot

#print axioms g21_iff_pivot
#print axioms g22_iff_pivot
#print axioms totality_iff_pivot
#print axioms target_iff_pivot
#print axioms universal_iff_pivot
#print axioms total_producer_iff_pivot
#print axioms material_iff_pivot
#print axioms operational_iff_pivot
#print axioms material_type_iff_pivot
#print axioms pair_iff_pivot
end MCore.Real.CanonicalSATWitnessGroups

namespace MCore.Real.CanonicalPhysicalVerifierGroups
open P01FullVerifierMachine P01FullVerifierPhysical

def physical_of_full (V : FullVerifierCertificate) : PhysicalVerifierRealization where
  stateCount := V.stateCount
  machine := V.machine
  blank_none := V.blank_none
  accepting := V.accepting
  timeBound := V.timeBound
  time_poly := V.time_poly
  halts := V.halts
  physical_eq_logical := V.correct

theorem physical_iff_full :
    Nonempty PhysicalVerifierRealization ↔ Nonempty FullVerifierCertificate := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.toFullVerifierCertificate⟩
  · rintro ⟨V⟩
    exact ⟨physical_of_full V⟩

theorem fast_target_iff_full :
    P01FastPathAttack.P01PhysicalVerifierTarget ↔ Nonempty FullVerifierCertificate :=
  physical_iff_full

#print axioms physical_of_full
#print axioms physical_iff_full
#print axioms fast_target_iff_full
end MCore.Real.CanonicalPhysicalVerifierGroups
