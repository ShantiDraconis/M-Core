import ATK.BSDCentralValueTail

open scoped BigOperators
open Finset Complex ATK.AtaqueBSD ATK.LigacaoBSDTestes ATK.BSDCentralValueTail
open ATK.PonteModularCurva32 ATK.PonteFatoresCurva32 ATK.PonteCoefCurva32

namespace ATK.BSDE32CentralPrefix

local notation "E" => ATK.CongruentCurve.E

theorem coef_two : coef E 2 = 0 := by
  have h : ATK.CongruentCurve.E.LFunction 2 = 0 := by
    simpa using fatoresPadrao.1 1 (by decide)
  simp [coef, h]

theorem coef_three : coef E 3 = 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := fatoresPadrao.2 3 (by decide) 1
  have h' := ATK.BaseGaussCurva32.traco_tres 3 (by decide)
  have h0 : ATK.CongruentCurve.E.LFunction 3 = 0 := by
    simpa [hecke, h'] using h
  simp [coef, h0]

theorem coef_four : coef E 4 = 0 := by
  have h : ATK.CongruentCurve.E.LFunction 4 = 0 := by
    simpa using fatoresPadrao.1 2 (by decide)
  simp [coef, h]

theorem central_prefix_five :
    (c32 : ℂ) * (1 + 1) * ∑ n ∈ range 5, term E c32 n =
      (2 : ℂ) * (Real.exp (-c32) : ℂ) := by
  norm_num [Finset.sum_range_succ, term, coef_zero, coef_um, coef_two, coef_three, coef_four]
  have hc : (c32 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c32_pos.ne'
  field_simp

theorem E32_central_exp_enclosure :
    ‖Lcurva32 1 - (2 : ℂ) * (Real.exp (-c32) : ℂ)‖ ≤
      2 * (Real.exp (-c32) ^ 5 / (1 - Real.exp (-c32))) := by
  simpa only [central_prefix_five] using E32_central_tail 5

end ATK.BSDE32CentralPrefix

#print axioms ATK.BSDE32CentralPrefix.coef_two
#print axioms ATK.BSDE32CentralPrefix.coef_three
#print axioms ATK.BSDE32CentralPrefix.coef_four
#print axioms ATK.BSDE32CentralPrefix.central_prefix_five
#print axioms ATK.BSDE32CentralPrefix.E32_central_exp_enclosure
