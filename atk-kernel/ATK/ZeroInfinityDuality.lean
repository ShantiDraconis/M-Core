import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ATK.ZeroInfinityDuality

theorem reciprocal_threshold (d M : ℝ) (hd : 0 < d) (hM : 0 < M) :
    d < 1 / M ↔ M < 1 / d := by
  rw [lt_div_iff₀ hM, lt_div_iff₀ hd, mul_comm d M]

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
    have he : 1 / (1 / ε) = ε := by
      simp [one_div]
    rw [he] at hh
    exact hh

theorem coexistence (x : ℝ) (hx : 0 ≤ x) :
    x / (1 + x) + 1 / (1 + x) = 1 := by
  have hn : 1 + x ≠ 0 := by linarith
  calc
    x / (1 + x) + 1 / (1 + x) = (x + 1) / (1 + x) := (add_div x 1 (1 + x)).symm
    _ = (1 + x) / (1 + x) := by rw [add_comm x 1]
    _ = 1 := div_self hn

end ATK.ZeroInfinityDuality

#print axioms ATK.ZeroInfinityDuality.reciprocal_threshold
#print axioms ATK.ZeroInfinityDuality.bilateral
#print axioms ATK.ZeroInfinityDuality.coexistence
