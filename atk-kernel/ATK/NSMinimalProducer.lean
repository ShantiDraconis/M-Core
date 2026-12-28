import Mathlib
namespace ATK.NSMinimalProducer
theorem minimal_iff (s ν D y a : ℝ) (hy : 0 < y) :
    max 0 (s - ν * D) / y ≤ a ↔ 0 ≤ a ∧ s ≤ ν * D + a * y := by
  rw [div_le_iff₀ hy, max_le_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨nonneg_of_mul_nonneg_left h0 hy, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨mul_nonneg h0 hy.le, by linarith⟩
end ATK.NSMinimalProducer
#print axioms ATK.NSMinimalProducer.minimal_iff
