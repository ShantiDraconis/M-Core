import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ATK.CompressionAudit

theorem balance (D n m h e δ r : ℝ) :
    D * (h - 3 * e) ≤ n * (h - m * r + e) + 2 * δ ↔
    n * m * r ≤ (3 * D + n) * e + 2 * δ - (D - n) * h := by
  constructor <;> intro H <;> linarith only [H]

theorem exclusion {ι : Type*} (a b : ι → ℝ) (r : ℝ)
    (bound : ∀ i, a i * r ≤ b i)
    (escape : 0 < r → ∃ i, b i < a i * r) : r ≤ 0 := by
  by_contra H
  obtain ⟨i, hi⟩ := escape (lt_of_not_ge H)
  exact (not_lt_of_ge (bound i)) hi

end ATK.CompressionAudit

#print axioms ATK.CompressionAudit.balance
#print axioms ATK.CompressionAudit.exclusion
