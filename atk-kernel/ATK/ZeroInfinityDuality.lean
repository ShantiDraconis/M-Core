import Mathlib

namespace ATK.ZeroInfinityDuality

theorem reciprocal_threshold (d M : ℝ) (hd : 0 < d) (hM : 0 < M) :
    d < 1 / M ↔ M < 1 / d := by
  constructor
  · intro h
    apply (lt_div_iff₀ hd).2
    have hh := (lt_div_iff₀ hM).1 h
    simpa [mul_comm] using hh
  · intro h
    apply (lt_div_iff₀ hM).2
    have hh := (lt_div_iff₀ hd).1 h
    simpa [mul_comm] using hh

theorem bilateral (D : ℕ → ℝ) (hD : ∀ n, 0 < D n) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, D n < ε) ↔
    (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, M < 1 / D n) := by
  constructor
  · intro h M hM
    obtain ⟨N, hN⟩ := h (1 / M) (one_div_pos.mpr hM)
    exact ⟨N, fun n hn => (reciprocal_threshold (D n) M (hD n) hM).mp (hN n hn)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (1 / ε) (one_div_pos.mpr hε)
    refine ⟨N, fun n hn => ?_⟩
    have hh := (reciprocal_threshold (D n) (1 / ε) (hD n) (one_div_pos.mpr hε)).mpr (hN n hn)
    simpa using hh

theorem coexistence (x : ℝ) (hx : 0 ≤ x) :
    x / (1 + x) + 1 / (1 + x) = 1 := by
  have hn : 1 + x ≠ 0 := by linarith
  rw [← add_div]
  rw [add_comm x 1, div_self hn]

end ATK.ZeroInfinityDuality

#print axioms ATK.ZeroInfinityDuality.reciprocal_threshold
#print axioms ATK.ZeroInfinityDuality.bilateral
#print axioms ATK.ZeroInfinityDuality.coexistence
