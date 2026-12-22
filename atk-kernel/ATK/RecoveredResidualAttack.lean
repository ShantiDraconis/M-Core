-- Recovered verbatim from external/pi/formal/ResidualAttack.lean blob 75cc81258fbed41970f6b26c14fa55f85672de05
import Mathlib
namespace ResidualAttack

noncomputable def residual (p : ℝ) (n : ℕ) : ℝ := p / 10^n

theorem removal (p : ℝ) (n : ℕ) :
    p - p * (1 - 1 / (10:ℝ)^n) = residual p n := by
  unfold residual
  ring

theorem recovery (p : ℝ) (n : ℕ) :
    (10:ℝ)^n * residual p n = p := by
  unfold residual
  field_simp

theorem positive (p : ℝ) (hp : 0 < p) (n : ℕ) :
    0 < residual p n := by
  unfold residual
  positivity

theorem separation (p q : ℝ) (n : ℕ) :
    residual p n = residual q n ↔ p = q := by
  constructor
  · intro h
    calc
      p = (10:ℝ)^n * residual p n := (recovery p n).symm
      _ = (10:ℝ)^n * residual q n := by rw [h]
      _ = q := recovery q n
  · intro h
    rw [h]

theorem energy (u v : ℝ) :
    (u+v)^2-u^2 = 2*u*v+v^2 := by ring

theorem coercive_injective (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ x y, c * |x-y| ≤ |f x-f y|) :
    Function.Injective f := by
  intro x y he
  have hh := h x y
  rw [he, sub_self, abs_zero] at hh
  have hz : |x-y| = 0 := by
    by_contra hn
    have hp : 0 < |x-y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
    exact (not_lt_of_ge hh) (mul_pos hc hp)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

end ResidualAttack
#print axioms ResidualAttack.removal
#print axioms ResidualAttack.recovery
#print axioms ResidualAttack.positive
#print axioms ResidualAttack.separation
#print axioms ResidualAttack.energy
#print axioms ResidualAttack.coercive_injective
