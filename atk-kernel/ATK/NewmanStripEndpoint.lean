import Mathlib
namespace ATK.NewmanStripEndpoint
theorem real_of_squared_strip (H : ℝ → ℂ → ℂ) (d t : ℝ)
    (h : ∀ z, H t z = 0 → z.im ^ 2 ≤ max 0 (d ^ 2 - 2*t))
    (ht : d ^ 2 ≤ 2*t) :
    ∀ z, H t z = 0 → z.im = 0 := by
  intro z hz
  have hb := h z hz
  rw [max_eq_left (by linarith : d ^ 2 - 2*t ≤ 0)] at hb
  nlinarith [sq_nonneg z.im]
theorem nonempty_of_strip_contraction (H : ℝ → ℂ → ℂ) (d : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ z, H t z = 0 →
      z.im ^ 2 ≤ max 0 (d ^ 2 - 2*t)) :
    {t : ℝ | ∀ z, H t z = 0 → z.im = 0}.Nonempty := by
  refine ⟨d ^ 2 / 2, ?_⟩
  exact real_of_squared_strip H d _ (h _ (by positivity)) (by ring_nf; rfl)
end ATK.NewmanStripEndpoint
#print axioms ATK.NewmanStripEndpoint.real_of_squared_strip
#print axioms ATK.NewmanStripEndpoint.nonempty_of_strip_contraction
