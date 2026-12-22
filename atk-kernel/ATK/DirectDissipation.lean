import Mathlib

namespace ATK.DirectDissipation

/-- Any nonnegative lower bound dominated by arbitrarily small positive
errors is zero. No prescribed approximation family is required. -/
theorem zero_of_arbitrary_error (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → d ≤ ε) : d = 0 := by
  by_contra hn
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
  have hh := h (d / 2) (by linarith)
  linarith

/-- A positive floor excludes arbitrary dissipation. -/
theorem floor_excludes_dissipation (d μ : ℝ) (hμ : 0 < μ)
    (hf : μ ≤ d) : ¬ (∀ ε : ℝ, 0 < ε → d ≤ ε) := by
  intro h
  have hh := h (μ / 2) (by linarith)
  linarith

end ATK.DirectDissipation

#print axioms ATK.DirectDissipation.zero_of_arbitrary_error
#print axioms ATK.DirectDissipation.floor_excludes_dissipation
