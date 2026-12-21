import Mathlib
namespace ATK.LCDU
noncomputable def excess (nu V Z Y : ℝ) : ℝ :=
  max 0 (V - nu * Z / 2) / Y
theorem excess_nonneg (nu V Z Y : ℝ) (hY : 0 ≤ Y) :
    0 ≤ excess nu V Z Y :=
  div_nonneg (le_max_left _ _) hY
theorem excess_bound (nu V Z Y : ℝ) (hY : 0 < Y) :
    V ≤ nu * Z / 2 + excess nu V Z Y * Y := by
  unfold excess
  rw [div_mul_cancel₀ _ (ne_of_gt hY)]
  linarith [le_max_right (0 : ℝ) (V - nu * Z / 2)]
theorem excess_minimal (nu V Z Y b : ℝ) (hY : 0 < Y)
    (hb : 0 ≤ b) (h : V ≤ nu * Z / 2 + b * Y) :
    excess nu V Z Y ≤ b := by
  unfold excess
  apply (div_le_iff₀ hY).2
  exact max_le (mul_nonneg hb hY.le) (by linarith)
theorem excess_bound_zero (nu V Z : ℝ) (h : V ≤ nu * Z / 2) :
    V ≤ nu * Z / 2 + excess nu V Z 0 * 0 := by
  simpa using h
theorem balance_absorption (nu V Z Y e : ℝ)
    (hY : 0 < Y) (hbal : e / 2 + nu * Z = V) :
    e + nu * Z ≤ 2 * excess nu V Z Y * Y := by
  have h := excess_bound nu V Z Y hY
  linarith
end ATK.LCDU
#print axioms ATK.LCDU.excess_nonneg
#print axioms ATK.LCDU.excess_bound
#print axioms ATK.LCDU.excess_minimal
#print axioms ATK.LCDU.excess_bound_zero
#print axioms ATK.LCDU.balance_absorption
