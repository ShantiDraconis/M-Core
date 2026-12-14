import Mathlib
namespace SD001DiscreteGap
theorem exclusion (r d : ℝ) (hr : 0 ≤ r) (hd : 0 < d)
    (gap : r ≠ 0 → d ≤ r)
    (h : r^2 / (1+r^2) < d^2 / (1+d^2)) : r = 0 := by
  by_contra hn
  have hle := gap hn
  have h1 : 0 < 1+r^2 := by positivity
  have h2 : 0 < 1+d^2 := by positivity
  have hs : d^2 ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ r+d by linarith)]
  have hc := (div_lt_div_iff₀ h1 h2).mp h
  nlinarith
theorem rank_threshold (m n : ℕ) :
    ((m : ℝ)-(n : ℝ))^2 / (1+((m : ℝ)-(n : ℝ))^2) < 1/2 ↔ m = n := by
  constructor
  · intro h
    have hp : 0 < 1+((m : ℝ)-(n : ℝ))^2 := by positivity
    have hh := (div_lt_iff₀ hp).mp h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hmn | hnm
    · have hk : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (show m+1 ≤ n by omega)
      nlinarith [sq_nonneg ((m : ℝ)-(n : ℝ)+1)]
    · have hk : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (show n+1 ≤ m by omega)
      nlinarith [sq_nonneg ((m : ℝ)-(n : ℝ)-1)]
  · rintro rfl
    norm_num
end SD001DiscreteGap
#print axioms SD001DiscreteGap.exclusion
#print axioms SD001DiscreteGap.rank_threshold
