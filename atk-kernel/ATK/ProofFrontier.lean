import Mathlib
namespace ATK.ProofFrontier
def Frontier (P : Prop) := { A : Prop // A → P }
def Covered {ι : Type} (A : ι → Prop) := ∃ i, A i
theorem alternative {A B P : Prop} (f : A → P) (g : B → P) : A ∨ B → P :=
  fun h => h.elim f g
theorem coverage {ι : Type} {A : ι → Prop} {P : Prop}
    (h : Covered A) (f : ∀ i, A i → P) : P := by
  obtain ⟨i, hi⟩ := h
  exact f i hi
def transport {P Q : Prop} (f : P → Q) (r : Frontier P) : Frontier Q :=
  ⟨r.val, fun h => f (r.property h)⟩
theorem residual_exact {A P : Prop} (h : A → P) (g : P → A) : A ↔ P :=
  ⟨h,g⟩
theorem obstruction {A P : Prop} (f : A → P) (h : ¬ P) : ¬ A :=
  fun a => h (f a)
theorem split {A P : Prop} (f : A → P) (g : ¬ A → P) : P := by
  classical
  exact (em A).elim f g
#print axioms alternative
#print axioms coverage
#print axioms transport
#print axioms residual_exact
#print axioms obstruction
#print axioms split
end ATK.ProofFrontier
