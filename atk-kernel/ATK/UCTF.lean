import ATK.TransversalSaturation
import ATK.CrossDomainCoercivity
import Mathlib

namespace ATK.UCTF

theorem invariant_transport {α β : Type*} (f : α → β) (I : β → ℝ)
    (T : α → α) (S : β → β)
    (comm : ∀ x, f (T x) = S (f x))
    (inv : ∀ y, I (S y) = I y) (x : α) :
    I (f (T x)) = I (f x) := by rw [comm, inv]

theorem energy_contraction (q : ℝ) (V : ℕ → ℝ)
    (hq : 0 ≤ q) (step : ∀ n, V (n+1) ≤ q * V n) :
    ∀ n, V n ≤ q^n * V 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      V (n+1) ≤ q * V n := step n
      _ ≤ q * (q^n * V 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q^(n+1) * V 0 := by rw [pow_succ]; ring

theorem quadratic_separation (x y : ℝ) :
    x^2 + y^2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg y]
    · by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg x]
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem reconstruction_unique {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (x y : α) (h : f x = f y) :
    x = y := hf h

theorem exact_rank_from_bounds (r a l u : ℕ)
    (hl : l ≤ r) (hu : r ≤ u) (ha : l = a) (hb : u = a) :
    r = a := by omega

#print axioms invariant_transport
#print axioms energy_contraction
#print axioms quadratic_separation
#print axioms reconstruction_unique
#print axioms exact_rank_from_bounds

end ATK.UCTF
