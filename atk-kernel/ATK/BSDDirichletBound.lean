import ATK.BSDGlobalEuler
import ATK.BSDUniversalCoefficientBound

/-! The actual Mathlib coefficients are bounded by n² and give absolute convergence in Re(s)>3. -/
namespace ATK.BSDDirichletBound

open ATK.BSDGlobalEuler

theorem lFunction_abs_bound (E : WeierstrassCurve ℚ) (n : ℕ) :
    |E.LFunction n| ≤ (n : ℤ) ^ 2 := by
  apply ATK.BSDUniversalCoefficientBound.global_bound E.LFunction
    (lFunction_multiplicative E)
  intro p hp k _
  rw [Int.abs_eq_natAbs, ← Int.natCast_pow]
  exact_mod_cast lFunction_primePower_bound E hp k

theorem lSeries_summable (E : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => ?_⟩
  rw [Complex.norm_intCast, ← Int.cast_abs, one_mul,
    show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast lFunction_abs_bound E n

theorem lSeries_summable_four (E : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 4 :=
  lSeries_summable E (by norm_num)

end ATK.BSDDirichletBound

#print axioms ATK.BSDDirichletBound.lFunction_abs_bound
#print axioms ATK.BSDDirichletBound.lSeries_summable
#print axioms ATK.BSDDirichletBound.lSeries_summable_four
