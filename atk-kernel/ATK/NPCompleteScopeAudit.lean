import Mathlib.Data.Set.Basic

namespace ATK.NPCompleteScopeAudit
/-- Logical shape of the two historical declarations. The outer binder scopes both
NPComplete L and the implication conclusion. It does not assert ∀ L, NPComplete L. -/
theorem equality_implies_each_complete_in_P {L : Type*}
    (P NP : Set L) (Hard : L → Prop) :
    P = NP → ∀ x : L, (x ∈ NP ∧ Hard x) → x ∈ P := by
  intro h x hx
  rw [h]
  exact hx.1

/-- Even in a model with P = NP, universal NP-completeness is not required by the implication. -/
theorem universal_completeness_not_required :
    ∃ (P NP : Set Bool) (Hard : Bool → Prop), P = NP ∧
      (∀ x : Bool, (x ∈ NP ∧ Hard x) → x ∈ P) ∧
      ¬ (∀ x : Bool, x ∈ NP ∧ Hard x) := by
  refine ⟨∅, ∅, fun _ => False, rfl, ?_, ?_⟩
  · exact equality_implies_each_complete_in_P _ _ _ rfl
  · intro h
    exact (h false).2

#print axioms equality_implies_each_complete_in_P
#print axioms universal_completeness_not_required
end ATK.NPCompleteScopeAudit
