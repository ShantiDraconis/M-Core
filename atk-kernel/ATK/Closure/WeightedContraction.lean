import Mathlib

namespace ATK.Closure.WeightedContraction

/-- A scale-dependent contraction telescopes after multiplication by its weight. -/
theorem weighted_step {a b u v : ℝ} (hv : 0 < v)
    (h : b ≤ u / v * a) : v * b ≤ u * a := by
  have he : u / v * a = (u * a) / v := by ring
  rw [he] at h
  exact (mul_comm b v ▸ (le_div_iff₀ hv).mp h)

/-- The weighted residual is bounded along an entire discrete chain. -/
theorem weighted_chain (D w : ℕ → ℝ)
    (h : ∀ k, w (k+1) * D (k+1) ≤ w k * D k) (k : ℕ) :
    w k * D k ≤ w 0 * D 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (h k).trans ih

theorem quantitative_bound (D w : ℕ → ℝ)
    (h : ∀ k, w (k+1) * D (k+1) ≤ w k * D k)
    (hw : ∀ k, 0 < w k) (k : ℕ) :
    D k ≤ (w 0 * D 0) / w k := by
  apply (le_div_iff₀ (hw k)).2
  rw [mul_comm]
  exact weighted_chain D w h k

end ATK.Closure.WeightedContraction

#print axioms ATK.Closure.WeightedContraction.weighted_step
#print axioms ATK.Closure.WeightedContraction.weighted_chain
#print axioms ATK.Closure.WeightedContraction.quantitative_bound
