import Mathlib
namespace SD001Transport
def B (r : ℝ) : ℝ := r^2 / (1+r^2)
theorem zero_iff (r : ℝ) : B r = 0 ↔ r = 0 := by
  have hd : 1+r^2 ≠ 0 := by positivity
  simp [B, div_eq_zero_iff, hd]
theorem inverse_bound (r e : ℝ) (he : e < 1) (h : B r ≤ e) :
    r^2 ≤ e / (1-e) := by
  have hd : 0 < 1+r^2 := by positivity
  have h' := (div_le_iff₀ hd).mp h
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  nlinarith
theorem monotone_nonnegative (r s : ℝ) (hr : 0 ≤ r) (h : r ≤ s) :
    B r ≤ B s := by
  have hd : 0 < 1+r^2 := by positivity
  have hs : 0 < 1+s^2 := by positivity
  unfold B
  apply (div_le_div_iff₀ hd hs).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s+r by linarith)]
theorem discrete_threshold (r d : ℝ) (hr : 0 ≤ r) (hd : 0 < d)
    (gap : r ≠ 0 → d ≤ r) : r = 0 ↔ B r < B d := by
  constructor
  · intro h
    subst r
    simp [B]
    positivity
  · intro h
    by_contra hn
    exact (not_lt_of_ge (monotone_nonnegative d r hd.le (gap hn))) h
end SD001Transport
#print axioms SD001Transport.zero_iff
#print axioms SD001Transport.inverse_bound
#print axioms SD001Transport.monotone_nonnegative
#print axioms SD001Transport.discrete_threshold
