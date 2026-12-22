import ATK.ProofFrontier
import ATK.RouteEmergence
namespace ATK.FrontierComposition
open ATK.ProofFrontier
theorem compose {A B P : Prop} (f : B → A) (g : A → P) : B → P :=
  fun b => g (f b)
theorem close {P : Prop} (r : Frontier P) (h : r.val) : P :=
  r.property h
theorem emerge_close (B : Prop → Prop) {A P : Prop}
    (h : ∀ Q, B Q → Q)
    (d : ATK.RouteEmergence.Derivation B A) (f : A → P) : P :=
  f (ATK.RouteEmergence.sound B h d)
theorem exact_frontier (P : Prop) : (∃ A : Prop, A ∧ (A → P)) ↔ P := by
  constructor
  · rintro ⟨A, ha, hf⟩
    exact hf ha
  · intro hp
    exact ⟨P, hp, id⟩
#print axioms compose
#print axioms close
#print axioms emerge_close
#print axioms exact_frontier
end ATK.FrontierComposition
