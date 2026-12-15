import Mathlib

namespace ATK.TransversalSaturation

theorem intersect_bounds (r l u l' u' : ℕ)
    (hl : l ≤ r) (hu : r ≤ u) (hl' : l' ≤ r) (hu' : r ≤ u') :
    max l l' ≤ r ∧ r ≤ min u u' :=
  ⟨max_le hl hl', le_min hu hu'⟩

theorem close_bounds (r l u : ℕ) (hl : l ≤ r) (hu : r ≤ u)
    (h : l = u) : r = l := by omega

theorem strict_width (l u l' u' : ℕ)
    (h1 : l ≤ l') (h2 : l' ≤ u') (h3 : u' ≤ u)
    (h4 : l < l' ∨ u' < u) : u' - l' < u - l := by omega

theorem exclusion {α : Type*} (C : α → Prop) (μ : α → ℕ)
    (step : ∀ x, C x → ∃ y, C y ∧ μ y < μ x) :
    ∀ x, ¬ C x := by
  have aux : ∀ n : ℕ, ∀ x : α, μ x = n → ¬ C x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hc
      obtain ⟨y, hy, hlt⟩ := step x hc
      exact ih (μ y) (by omega) y rfl hy
  intro x
  exact aux (μ x) x rfl

theorem transport {P Q R : Prop} (p : P) (f : P → Q) (g : Q → R) : R :=
  g (f p)

theorem reject_route {P Q : Prop} (p : P) (nq : ¬ Q) : ¬ (P → Q) :=
  fun f => nq (f p)

theorem equivalence_not_producer : ¬ (∀ P Q : Prop, (P ↔ Q) → P) := by
  intro h
  exact h False False Iff.rfl

#print axioms intersect_bounds
#print axioms close_bounds
#print axioms strict_width
#print axioms exclusion
#print axioms transport
#print axioms reject_route
#print axioms equivalence_not_producer

end ATK.TransversalSaturation
