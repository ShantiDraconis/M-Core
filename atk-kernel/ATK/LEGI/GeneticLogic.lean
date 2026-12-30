import ATK.LEGI.Correspondence
namespace ATK.LEGI
def reverseRelation {X : Type*} (r : X → X → Prop) : X → X → Prop :=
  fun x y => r y x
theorem reverse_twice {X : Type*} (r : X → X → Prop) :
    reverseRelation (reverseRelation r) = r := rfl

def Obstruction {X : Type*} (P : X → Prop) := {x : X // ¬ P x}
theorem no_obstruction_iff {X : Type*} (P : X → Prop) :
    IsEmpty (Obstruction P) ↔ ∀ x, P x := by
  classical
  constructor
  · intro h x
    by_contra hn
    exact h.false ⟨x,hn⟩
  · intro h
    exact ⟨fun x => x.property (h x.val)⟩
end ATK.LEGI
