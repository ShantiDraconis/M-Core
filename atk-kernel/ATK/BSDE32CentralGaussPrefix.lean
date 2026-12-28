import ATK.BSDE32CentralPrefix

open scoped BigOperators
open Finset Complex ATK.AtaqueBSD ATK.LigacaoBSDTestes ATK.BSDCentralValueTail
open ATK.PonteModularCurva32 ATK.PonteFatoresCurva32 ATK.PonteCoefCurva32
open ATK.BSDE32CentralPrefix

namespace ATK.BSDE32CentralGaussPrefix

local notation "E" => ATK.CongruentCurve.E

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem coef_five : coef E 5 = -2 := by
  have h : ATK.CongruentCurve.E.LFunction 5 = -2 := by rw [coef_caixa]; decide
  norm_num [coef, h]

theorem coef_six : coef E 6 = 0 := by
  have h : ATK.CongruentCurve.E.LFunction 6 = 0 := by rw [coef_caixa]; decide
  norm_num [coef, h]

theorem coef_seven : coef E 7 = 0 := by
  have h : ATK.CongruentCurve.E.LFunction 7 = 0 := by rw [coef_caixa]; decide
  norm_num [coef, h]

theorem coef_eight : coef E 8 = 0 := by
  have h : ATK.CongruentCurve.E.LFunction 8 = 0 := by rw [coef_caixa]; decide
  norm_num [coef, h]

theorem coef_nine : coef E 9 = -3 := by
  have h : ATK.CongruentCurve.E.LFunction 9 = -3 := by rw [coef_caixa]; decide
  norm_num [coef, h]

theorem coef_ten : coef E 10 = 0 := by
  have h : ATK.CongruentCurve.E.LFunction 10 = 0 := by rw [coef_caixa]; decide
  norm_num [coef, h]

theorem central_prefix_eleven :
    (c32 : ℂ) * (1 + 1) * ∑ n ∈ range 11, term E c32 n =
      (2 : ℂ) * (Real.exp (-c32) : ℂ) -
      (4 / 5 : ℂ) * (Real.exp (-(c32 * 5)) : ℂ) -
      (2 / 3 : ℂ) * (Real.exp (-(c32 * 9)) : ℂ) := by
  norm_num [Finset.sum_range_succ, term, coef_zero, coef_um, coef_two, coef_three, coef_four,
    coef_five, coef_six, coef_seven, coef_eight, coef_nine, coef_ten]
  have hc : (c32 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c32_pos.ne'
  push_cast
  field_simp
  <;> ring

theorem E32_central_gauss_enclosure :
    ‖Lcurva32 1 - ((2 : ℂ) * (Real.exp (-c32) : ℂ) -
      (4 / 5 : ℂ) * (Real.exp (-(c32 * 5)) : ℂ) -
      (2 / 3 : ℂ) * (Real.exp (-(c32 * 9)) : ℂ))‖ ≤
      2 * (Real.exp (-c32) ^ 11 / (1 - Real.exp (-c32))) := by
  simpa only [central_prefix_eleven] using E32_central_tail 11

end ATK.BSDE32CentralGaussPrefix

#print axioms ATK.BSDE32CentralGaussPrefix.coef_five
#print axioms ATK.BSDE32CentralGaussPrefix.coef_six
#print axioms ATK.BSDE32CentralGaussPrefix.coef_seven
#print axioms ATK.BSDE32CentralGaussPrefix.coef_eight
#print axioms ATK.BSDE32CentralGaussPrefix.coef_nine
#print axioms ATK.BSDE32CentralGaussPrefix.coef_ten
#print axioms ATK.BSDE32CentralGaussPrefix.central_prefix_eleven
#print axioms ATK.BSDE32CentralGaussPrefix.E32_central_gauss_enclosure
