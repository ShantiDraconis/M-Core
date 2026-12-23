import ATK.FinalRootSpec

namespace ATK.FinalRootResidualAssembly
open ATK.FinalRootSpec

structure ResidualParameters (S : VerificationSpec) where
  residual : S.Obligation → ℝ
  unresolvedDimension : ℕ

def Closed {S : VerificationSpec} (R : ResidualParameters S) : Prop :=
  (∀ p, R.residual p = 0) ∧ R.unresolvedDimension = 0

structure Integrity {S : VerificationSpec} (I : UniversalIndex S) : Prop where
  complete : S.complete
  faithful : S.faithful
  provenance : S.provenance
  empirical : S.empiricalValidation
  coverage : ∀ p, I.covered p
  acyclic : WellFounded I.dependency

theorem verified_of_closed {S : VerificationSpec}
    (I : UniversalIndex S) (R : ResidualParameters S)
    (hI : Integrity I)
    (sound : Closed R → ∀ p, S.statement p)
    (hR : Closed R) : VERIFIED_INDEX I :=
  ⟨hI.complete, hI.faithful, hI.provenance, hI.empirical,
    hI.coverage, hI.acyclic, sound hR⟩

def assemble {S : VerificationSpec}
    (I : UniversalIndex S) (R : ResidualParameters S)
    (hI : Integrity I)
    (sound : Closed R → ∀ p, S.statement p)
    (hR : Closed R) : FINAL_ROOT S :=
  ⟨I, verified_of_closed I R hI sound hR⟩

theorem preserves_index {S : VerificationSpec}
    (I : UniversalIndex S) (R : ResidualParameters S)
    (hI : Integrity I)
    (sound : Closed R → ∀ p, S.statement p)
    (hR : Closed R) :
    (assemble I R hI sound hR).val = I := rfl

theorem terminal_statements {S : VerificationSpec}
    (r : FINAL_ROOT S) : ∀ p, S.statement p :=
  r.property.2.2.2.2.2.2

end ATK.FinalRootResidualAssembly

#print axioms ATK.FinalRootResidualAssembly.verified_of_closed
#print axioms ATK.FinalRootResidualAssembly.assemble
#print axioms ATK.FinalRootResidualAssembly.preserves_index
#print axioms ATK.FinalRootResidualAssembly.terminal_statements
