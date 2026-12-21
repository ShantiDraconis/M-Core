import Mathlib
namespace ATK.RouteEmergence
variable (B : Prop → Prop)
inductive Derivation : Prop → Prop where
  | base {P : Prop} : B P → Derivation P
  | mp {P Q : Prop} : Derivation (P → Q) → Derivation P → Derivation Q
def Stage : Nat → Prop → Prop
  | 0, P => B P
  | n+1, P => Stage n P ∨ ∃ Q : Prop, Stage n (Q → P) ∧ Stage n Q
theorem sound (h : ∀ P, B P → P) {P : Prop} (d : Derivation B P) : P := by
  induction d with
  | base hb => exact h _ hb
  | mp _ _ hf hp => exact hf hp
theorem stage_derivation (n : Nat) (P : Prop) (h : Stage B n P) : Derivation B P := by
  induction n generalizing P with
  | zero => exact Derivation.base h
  | succ n ih =>
    rcases h with h | ⟨Q, hf, hp⟩
    · exact ih P h
    · exact Derivation.mp (ih (Q → P) hf) (ih Q hp)
theorem stage_mono (n : Nat) (P : Prop) : Stage B n P → Stage B (n+1) P :=
  fun h => Or.inl h
#print axioms sound
#print axioms stage_derivation
#print axioms stage_mono
end ATK.RouteEmergence
