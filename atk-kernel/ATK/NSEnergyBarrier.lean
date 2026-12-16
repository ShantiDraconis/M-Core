import Mathlib

namespace ATK.NSEnergyBarrier

/-- A scalar countermodel to obtaining bounded enstrophy from a finite
energy budget and a cubic differential upper bound alone.
On 0 <= t < 1, y(t) = (1-t)^(-1/2). Its exact primitive is
2*(1-sqrt(1-t)); hence the primitive stays below 2. -/
noncomputable def y (t : ℝ) : ℝ := 1 / Real.sqrt (1-t)
noncomputable def budget (t : ℝ) : ℝ := 2 * (1 - Real.sqrt (1-t))

theorem y_pos (t : ℝ) (ht : t < 1) : 0 < y t := by
  unfold y
  exact div_pos one_pos (Real.sqrt_pos.2 (sub_pos.2 ht))

theorem budget_le_two (t : ℝ) : budget t ≤ 2 := by
  unfold budget
  linarith [Real.sqrt_nonneg (1-t)]

theorem cubic_relation (t : ℝ) (ht : t < 1) :
    2 * (1-t) * (y t)^3 = 2 * y t := by
  have hs : Real.sqrt (1-t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (sub_pos.2 ht))
  have hsq := Real.sq_sqrt (sub_nonneg.2 ht.le)
  unfold y
  field_simp [hs] <;> nlinarith

/-- Explicit unboundedness witnesses, with time always in [0,1). -/
theorem unbounded (B : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ B < y t := by
  let b : ℝ := |B| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg B]
  let t : ℝ := 1 - 1 / b^2
  have hdiv : 0 < 1 / b^2 := by positivity
  have ht : t < 1 := by dsimp [t]; linarith
  refine ⟨t, ?_, ht, ?_⟩
  · dsimp [t]
    have hsq : 1 ≤ b^2 := by nlinarith
    have hle : 1 / b^2 ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hsq)
    linarith
  · have he : 1-t = (1/b)^2 := by dsimp [t]; ring
    unfold y
    rw [he, Real.sqrt_sq (by positivity : 0 ≤ 1/b)]
    have he' : 1 / (1 / b) = b := by field_simp [ne_of_gt hb]
    rw [he']
    dsimp [b]
    linarith [le_abs_self B]

end ATK.NSEnergyBarrier

#print axioms ATK.NSEnergyBarrier.y_pos
#print axioms ATK.NSEnergyBarrier.budget_le_two
#print axioms ATK.NSEnergyBarrier.cubic_relation
#print axioms ATK.NSEnergyBarrier.unbounded
