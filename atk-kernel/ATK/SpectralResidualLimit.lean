import Mathlib

namespace ATK.SpectralResidualLimit

open Filter

theorem limit_nonnegative (a : ℝ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n)
    (hl : Tendsto g atTop (nhds a)) : 0 ≤ a :=
  ge_of_tendsto hl (Filter.Eventually.of_forall hg)

theorem eventual_negative (a : ℝ) (g : ℕ → ℝ)
    (ha : a < 0) (hl : Tendsto g atTop (nhds a)) :
    ∀ᶠ n in atTop, g n < 0 :=
  hl.eventually (gt_mem_nhds ha)

theorem residual_negative (a g e δ : ℝ)
    (h : a = g + e) (he : |e| ≤ δ) (hg : g < -δ) : a < 0 := by
  have hu := le_abs_self e
  linarith

theorem residual_positive (a g e δ : ℝ)
    (h : a = g + e) (he : |e| ≤ δ) (hg : δ ≤ g) : 0 ≤ a := by
  have hu := neg_abs_le e
  linarith

#print axioms limit_nonnegative
#print axioms eventual_negative
#print axioms residual_negative
#print axioms residual_positive

end ATK.SpectralResidualLimit
