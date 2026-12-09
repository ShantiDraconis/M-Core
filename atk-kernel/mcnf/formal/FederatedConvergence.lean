import Lean
namespace FederatedConvergence
theorem meet {H M T : Prop} (forward : H → M) (backward : M → T) : H → T :=
  fun h => backward (forward h)
theorem incompatible {H M T : Prop} (forward : H → M) (obstruction : M → ¬ T) : H → ¬ T :=
  fun h => obstruction (forward h)
theorem transport {A B C : Prop} (bridge : A ↔ B) (route : B → C) : A → C :=
  fun a => route (bridge.mp a)
theorem envelope_not_selection : ¬ (∀ P : Prop, (P ∨ ¬ P) → P) := by
  intro h
  exact h False (Or.inr (fun f => f))
#print axioms meet
#print axioms incompatible
#print axioms transport
#print axioms envelope_not_selection
end FederatedConvergence
