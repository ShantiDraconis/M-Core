import ATK.BSDE32CentralGaussPrefix

open Complex ATK.AtaqueBSD ATK.LigacaoBSD ATK.LigacaoBSDTestes ATK.BSDCentralValueTail
open ATK.PonteModularCurva32

namespace ATK.BSDCentralReality

theorem term_im_zero (W : WeierstrassCurve ℚ) (c : ℝ) (n : ℕ) :
    (term W c n).im = 0 := by
  have h1 : ((W.LFunction n : ℤ) : ℂ).im = 0 := by simp
  rw [term, coef, Complex.mul_im, h1, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

theorem series_im_zero (W : WeierstrassCurve ℚ) {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, term W c n).im = 0 := by
  have hi := Complex.hasSum_im (norm_summable W hc).of_norm.hasSum
  have hz : HasSum (fun _ : ℕ => (0 : ℝ)) (∑' n : ℕ, term W c n).im := by
    simpa only [term_im_zero] using hi
  exact hz.unique hasSum_zero

theorem central_real_pos {W : WeierstrassCurve ℚ} {c : ℝ} (hc : 0 < c)
    (hq : Real.exp (-c) < 1 / 2) (hM : PonteModular W c 1)
    {F : ℂ → ℂ} (hF : Continuacao W F) :
    (F 1).im = 0 ∧ 0 < (F 1).re := by
  rw [continuacao_eq hc (cotaCoef_all W) one_ne_zero hM hF, Lc_um]
  change ((c : ℂ) * (1 + 1) * (∑' n, term W c n)).im = 0 ∧
      0 < ((c : ℂ) * (1 + 1) * (∑' n, term W c n)).re
  constructor
  · simp [Complex.mul_im, series_im_zero W hc]
  · have hpos := serie_re_pos hc (cotaCoef_all W) hq
    change 0 < (∑' n, term W c n).re at hpos
    simp [Complex.mul_re, Complex.mul_im]
    positivity

theorem E32_central_real_pos :
    (Lcurva32 1).im = 0 ∧ 0 < (Lcurva32 1).re :=
  central_real_pos c32_pos exp_neg_c32 ponteModular_curva32 existe_continuacao

end ATK.BSDCentralReality

#print axioms ATK.BSDCentralReality.term_im_zero
#print axioms ATK.BSDCentralReality.series_im_zero
#print axioms ATK.BSDCentralReality.central_real_pos
#print axioms ATK.BSDCentralReality.E32_central_real_pos
