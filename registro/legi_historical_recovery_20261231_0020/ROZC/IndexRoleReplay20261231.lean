
import ROZC.AssumedFamilyCertificate
namespace ROZC
/-- The index is an inhabitant of a family-dependent data carrier. It is not
a standalone proposition, and the original consumer still consumes it. -/
theorem replay_index_role {M : ZetaModel} (T : AssumedOffCriticalFamilyTheory M)
    (j : T.family.Index) : ¬ RH M :=
  assumed_family_not_RH T j

/-- Family-level inhabitation is exactly existence of an off-critical
witness in the same model. Neither direction creates a witness ex nihilo. -/
theorem assumed_family_inhabitation_iff_witness {M : ZetaModel} :
    (∃ T : AssumedOffCriticalFamilyTheory M, Nonempty T.family.Index) ↔
      Nonempty (OffCriticalZeroWitness M) := by
  constructor
  · rintro ⟨T,⟨j⟩⟩
    exact ⟨T.family.witness j⟩
  · intro h
    obtain ⟨w⟩ := h
    let F : OffCriticalZeroFamily M := {
      Index := PUnit
      state := fun _ => w.rho
      zero := fun _ => w.zero
      nontrivial := fun _ => w.nontrivial_zero
      off_line := fun _ => w.off_line }
    exact ⟨⟨F⟩,⟨PUnit.unit⟩⟩

theorem no_family_index_of_RH {M : ZetaModel} (T : AssumedOffCriticalFamilyTheory M)
    (hRH : RH M) : ¬ Nonempty T.family.Index :=
  fun ⟨j⟩ => assumed_family_not_RH T j hRH

#print axioms replay_index_role
#print axioms assumed_family_inhabitation_iff_witness
#print axioms no_family_index_of_RH
end ROZC

