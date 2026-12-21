import Mathlib

namespace ATK.RHCaptureAlgebra

/-- Algebraic one-direction capture, with the optimum displayed explicitly. -/
theorem quadratic_capture (d b s y : ℝ) (hs : 0 < s) :
    d - b^2 / s ≤ d - 2*b*y + s*y^2 := by
  have h := mul_nonneg hs.le (sq_nonneg (y - b/s))
  have he : s * (y - b/s)^2 = s*y^2 - 2*b*y + b^2/s := by
    field_simp [ne_of_gt hs] <;> ring
  rw [he] at h
  linarith

theorem quadratic_capture_attained (d b s : ℝ) (hs : 0 < s) :
    d - 2*b*(b/s) + s*(b/s)^2 = d - b^2/s := by
  field_simp [ne_of_gt hs] <;> ring

/-- One relative capture step admits an exponential upper bound. -/
theorem relative_capture_step (d a : ℝ) (hd : 0 ≤ d) :
    d * (1-a) ≤ d * Real.exp (-a) := by
  apply mul_le_mul_of_nonneg_left _ hd
  have h := Real.add_one_le_exp (-a)
  linarith

/-- Finite relative capture estimate; no arithmetic divergence is assumed. -/
theorem finite_capture_bound (d a : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n)
    (hstep : ∀ n, d (n+1) = d n * (1-a n)) (n : ℕ) :
    d n ≤ d 0 * Real.exp (- ∑ k ∈ Finset.range n, a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep, Finset.sum_range_succ, neg_add_rev, Real.exp_add]
    calc
      d n * (1-a n) ≤ d n * Real.exp (-a n) :=
        relative_capture_step _ _ (hd n)
      _ ≤ (d 0 * Real.exp (- ∑ k ∈ Finset.range n, a k)) * Real.exp (-a n) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = d 0 * (Real.exp (-a n) * Real.exp (- ∑ k ∈ Finset.range n, a k)) := by ring

end ATK.RHCaptureAlgebra

#print axioms ATK.RHCaptureAlgebra.quadratic_capture
#print axioms ATK.RHCaptureAlgebra.quadratic_capture_attained
#print axioms ATK.RHCaptureAlgebra.relative_capture_step
#print axioms ATK.RHCaptureAlgebra.finite_capture_bound
