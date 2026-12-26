import ATK.BSDSharpBound
import ATK.LigacaoBSDTestes

namespace ATK.BSDSharpConvergence

theorem lSeries_summable_sharp (E : WeierstrassCurve ℚ) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (ATK.LigacaoBSDTestes.coef E) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => ?_⟩
  rw [ATK.LigacaoBSDTestes.coef, Complex.norm_intCast, ← Int.cast_abs, one_mul,
    show (2 : ℝ) - 1 = (1 : ℕ) by norm_num, Real.rpow_natCast, pow_one]
  exact_mod_cast ATK.BSDGlobalEuler.lFunction_abs_bound_sharp E n

theorem ordem_ne_top_all {W : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (h : ATK.LigacaoBSD.Continuacao W F) : analyticOrderAt F 1 ≠ ⊤ :=
  ATK.LigacaoBSDTestes.ordem_ne_top
    (lSeries_summable_sharp W (s := 3) (by norm_num)) h

end ATK.BSDSharpConvergence

#print axioms ATK.BSDSharpConvergence.lSeries_summable_sharp
#print axioms ATK.BSDSharpConvergence.ordem_ne_top_all
