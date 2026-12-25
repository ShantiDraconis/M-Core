import MCore.Real.P01PostMinCutClosure
import MCore.Real.CanonicalPSubsetNP
import MCore.Real.P01ExactSubset
import MCore.Real.P01ParserFrontierDischarge
import MCore.Real.PNPCookLevinMaterialMinCut
import MCore.Real.P02TotalCandidateFailureMinCut
import MCore.Real.P01VerifierPhaseMinCutStructural
import MCore.Real.PNPMaterialInhabitant
import MCore.Real.P01IntegratedNTMFrontier
import MCore.Real.P01FastPathAttack
import MCore.Real.IntegratedMaterialProofs

namespace MCore.Real.P01RecoveredTerminalParameters

-- Exact original physical witness, not a new endpoint or assumption.
def raw : P01RawTotalizationMinCut.RawDecodeNoneFailClosed :=
  P01RawTotalizationProducer.rawDecodeNoneFailClosedProducer

theorem rawGap : P01RawTotalizationMinCut.P01RawTotalizationGap := ⟨raw⟩
def core : P01CheckedVerifierGlobalCoreV2.CheckedVerifierGlobalCore := raw.toGlobalCore
theorem coreGap : P01CheckedVerifierGlobalCoreV2.P01MechanicalGlobalExecutionGap := ⟨core⟩
theorem mechanicalGap : P01VerifierPhaseMinCutStructural.P01MechanicalMinCut :=
  ⟨core.toVerifierPhase⟩
def construction : P01FinalCertificate.P01MachineConstruction :=
  P01IntegratedAssembly.construction P01WitnessPrepGlobal.prepPhase core.toVerifierPhase
theorem constructionGap : P01FinalCertificate.P01ConstructionGap := ⟨construction⟩
def integratedFrontier : P01IntegratedNTMFrontier.IntegratedP01Construction :=
  construction
theorem integratedTarget : P01FastPathAttack.P01IntegratedConstructionTarget := constructionGap
theorem t1dTarget : P01ConstructionClose.T1DTarget := constructionGap
def integratedConstruction : P01ConstructionClose.IntegratedSATNTMConstruction := construction
theorem satInNP : CanonicalSATBoundary.SATInNPGap CanonicalCircuitBits.circuitBitEncoding :=
  P01PostMinCutClosure.canonical_sat_in_np_closed
theorem frontierP01 : P01RecursiveFiniteControlFrontier.P01Target := satInNP
theorem totalCandidateNP : CanonicalFinalProof.InNP P02TotalCandidateFailureMinCut.CanonicalSAT :=
  satInNP
theorem materialNP : CanonicalFinalProof.InNP PNPMaterialInhabitant.CanonicalSATBits := satInNP
theorem subsetNP : ∀ L : CanonicalFinalProof.BitLanguage,
    CanonicalFinalProof.InP L → CanonicalFinalProof.InNP L :=
  CanonicalPSubsetNP.inP_subset_inNP

-- Applications of recovered machine witnesses through each historical consumer.
theorem rawConsumer : P01FinalCertificate.P01ConstructionGap :=
  P01RawTotalizationMinCut.raw_totalization_gap_closes_p01 rawGap
theorem coreConsumer : P01FinalCertificate.P01ConstructionGap :=
  P01CheckedVerifierGlobalCoreV2.mechanical_gap_closes_p01 coreGap
theorem mechanicalConsumer : P01FinalCertificate.P01ConstructionGap :=
  P01VerifierPhaseMinCutStructural.p01ConstructionGap_of_verifierPhase mechanicalGap
theorem frontierConsumer : CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  P01RecursiveFiniteControlFrontier.p01_promotion_requires_canonical_closure frontierP01
theorem integratedFrontierConsumer :
    CanonicalSATBoundary.SATInNPGap CanonicalCircuitBits.circuitBitEncoding :=
  P01IntegratedNTMFrontier.construction_only_closes integratedFrontier
theorem integratedTargetConsumer :
    CanonicalSATBoundary.SATInNPGap CanonicalCircuitBits.circuitBitEncoding :=
  P01FastPathAttack.integrated_target_closes_P01 integratedTarget
theorem t1dConsumer : CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  P01ConstructionClose.t1d_promotes t1dTarget
theorem integratedConstructionConsumer : CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  P01ConstructionClose.integrated_construction_closes_T1 integratedConstruction

#print axioms rawConsumer
#print axioms coreConsumer
#print axioms mechanicalConsumer
#print axioms frontierConsumer
#print axioms integratedFrontierConsumer
#print axioms integratedTargetConsumer
#print axioms t1dConsumer
#print axioms integratedConstructionConsumer

-- Direct substitution into exact consumers.  Other genuine premises remain.
theorem oriented
    (T : PNPEqualityBranchMinCut.CanonicalSATCompletenessTransfer) :
    Nonempty (PNPEqualityBranchMinCut.PNPFinalOrientation T subsetNP) :=
  PNPEqualityBranchMinCut.orient_from_canonicalSAT T subsetNP
theorem equality
    (M : PNPCookLevinMaterialMinCut.CanonicalSATCompletenessMaterializer)
    (h : CanonicalFinalProof.InP PNPCookLevinMaterialMinCut.CanonicalSAT) :
    ∀ L : CanonicalFinalProof.BitLanguage,
      CanonicalFinalProof.InP L ↔ CanonicalFinalProof.InNP L :=
  PNPCookLevinMaterialMinCut.materializer_closes_equality_branch M h subsetNP
theorem separation_of_failure
    (P : P02TotalCandidateFailureMinCut.TotalSemanticFailureProducer) :
    CanonicalFinalProof.PneqNP :=
  P02TotalCandidateFailureMinCut.totalSemanticFailureProducer_closes_internal_endpoint
    totalCandidateNP P
theorem material_of_lower_bound
    (h : ¬ CanonicalFinalProof.InP PNPMaterialInhabitant.CanonicalSATBits) :
    PNPMaterialInhabitant.MaterialAprioriBoundPNP :=
  PNPMaterialInhabitant.material_apriori_bound_PNP_of materialNP h
theorem originalIntegratedConsumer :
    CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  IntegratedMaterialProofs.p01_of_material_machine construction

#print axioms raw
#print axioms rawGap
#print axioms core
#print axioms coreGap
#print axioms mechanicalGap
#print axioms construction
#print axioms constructionGap
#print axioms integratedFrontier
#print axioms integratedTarget
#print axioms t1dTarget
#print axioms integratedConstruction
#print axioms satInNP
#print axioms frontierP01
#print axioms totalCandidateNP
#print axioms materialNP
#print axioms subsetNP
#print axioms oriented
#print axioms equality
#print axioms separation_of_failure
#print axioms material_of_lower_bound
#print axioms originalIntegratedConsumer

end MCore.Real.P01RecoveredTerminalParameters
