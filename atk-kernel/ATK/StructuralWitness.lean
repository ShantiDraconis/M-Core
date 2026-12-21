import Mathlib
namespace ATK.StructuralWitness
def StructuralClosure {T : Type} (P : T → Prop) : Prop :=
  ∀ t, P t
def MathematicalClosure {T : Type} (P : T → Prop) : Prop :=
  ∀ t, P t
theorem equivalence {T : Type} (P : T → Prop) :
    StructuralClosure P ↔ MathematicalClosure P := Iff.rfl
theorem metadata_not_sufficient :
    ¬ (∀ P : Prop, True → P) := by
  intro h
  exact h False trivial
def witness {T : Type} (P : T → Prop) (h : StructuralClosure P) :
    { f : T → Prop // ∀ t, f t } := ⟨P, h⟩
#print axioms equivalence
#print axioms metadata_not_sufficient
#print axioms witness
end ATK.StructuralWitness
