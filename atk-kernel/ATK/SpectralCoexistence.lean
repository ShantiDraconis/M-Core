import Mathlib

namespace ATK.SpectralCoexistence

theorem sum_product_iff (a b : ℝ) :
    (0 ≤ a ∧ 0 ≤ b) ↔ (0 ≤ a+b ∧ 0 ≤ a*b) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨add_nonneg ha hb, mul_nonneg ha hb⟩
  · rintro ⟨hs,hp⟩
    constructor <;> by_contra! h
    · have hb : 0 < b := by linarith
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos h hb)
    · have ha : 0 < a := by linarith
      exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg ha h)

theorem exact_zero_of_tolerance (x : ℝ) (h : ∀ e : ℝ, 0 < e → |x| ≤ e) :
    x = 0 := by
  by_contra hn
  have hp : 0 < |x| := abs_pos.mpr hn
  have hh := h (|x| / 2) (by linarith)
  linarith

theorem residual_transfer (a g e : ℝ) (h : a = g + e)
    (hg : 0 ≤ g) (δ : ℝ) (he : |e| ≤ δ) : -δ ≤ a := by
  have hl := neg_abs_le e
  linarith

theorem positive_of_arbitrary_residual (a : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g e : ℝ, a = g+e ∧ 0 ≤ g ∧ |e| ≤ δ) :
    0 ≤ a := by
  by_contra! hn
  obtain ⟨g,e,he,hg,hr⟩ := h (-a/2) (by linarith)
  have hh := residual_transfer a g e he hg (-a/2) hr
  linarith

theorem negative_witness_transfer (a g e δ : ℝ)
    (h : a = g+e) (he : |e| ≤ δ) (hg : g < -δ) : a < 0 := by
  have hu := le_abs_self e
  linarith

theorem polarity_decomposition (x : ℝ) :
    x = max x 0 - max (-x) 0 ∧
    |x| = max x 0 + max (-x) 0 ∧
    max x 0 * max (-x) 0 = 0 := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0), abs_of_nonneg h]
    simp
  · have hn : x ≤ 0 := by linarith
    rw [max_eq_right hn, max_eq_left (by linarith : 0 ≤ -x), abs_of_nonpos hn]
    simp

theorem shared_polarity {ι : Type} (Q : ι → ℝ) :
    (¬ ∀ p, 0 ≤ Q p) ↔ ∃ p, Q p < 0 := by
  push_neg
  rfl

#print axioms sum_product_iff
#print axioms exact_zero_of_tolerance
#print axioms residual_transfer
#print axioms positive_of_arbitrary_residual
#print axioms negative_witness_transfer
#print axioms polarity_decomposition
#print axioms shared_polarity

end ATK.SpectralCoexistence
