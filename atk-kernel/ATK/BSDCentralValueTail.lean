import ATK.BSDE32ExactConsumers

open scoped BigOperators
open Finset Complex ATK.AtaqueBSD ATK.LigacaoBSD ATK.LigacaoBSDTestes

namespace ATK.BSDCentralValueTail

noncomputable def term (W : WeierstrassCurve ℚ) (c : ℝ) (n : ℕ) : ℂ :=
  coef W n * ((Real.exp (-(c * n)) / (c * n) : ℝ) : ℂ)

theorem term_norm_le (W : WeierstrassCurve ℚ) {c : ℝ} (hc : 0 < c)
    (n : ℕ) : ‖term W c n‖ ≤ (1 / c) * Real.exp (-c) ^ n := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact cota_integral_termo hc (cotaCoef_all W) n

theorem norm_summable (W : WeierstrassCurve ℚ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n => ‖term W c n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (term_norm_le W hc)
    (summable_serie hc (cotaCoef_all W))

theorem tail (W : WeierstrassCurve ℚ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ‖(∑' n : ℕ, term W c n) - ∑ n ∈ range N, term W c n‖ ≤
      (1 / c) * (Real.exp (-c) ^ N / (1 - Real.exp (-c))) := by
  let q := Real.exp (-c)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := norm_summable W hc
  have hsum := hs.of_norm
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hn : Summable (fun n : ℕ => ‖term W c (n + N)‖) :=
    (summable_nat_add_iff N).mpr hs
  have hg : HasSum (fun n : ℕ => (1 / c) * q ^ (n + N))
      ((1 / c) * (q ^ N / (1 - q))) := by
    have h := ((hasSum_geometric_of_lt_one hq0 hq1).mul_right (q ^ N)).mul_left (1 / c)
    convert h using 1
    · ext n
      rw [pow_add]
    · ring
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_mono hg.summable
    (fun n => term_norm_le W hc (n + N))).trans_eq hg.tsum_eq)

theorem central_tail {W : WeierstrassCurve ℚ} {c : ℝ} (hc : 0 < c)
    (hM : PonteModular W c 1) {F : ℂ → ℂ} (hF : Continuacao W F) (N : ℕ) :
    ‖F 1 - (c : ℂ) * (1 + 1) * ∑ n ∈ range N, term W c n‖ ≤
      2 * (Real.exp (-c) ^ N / (1 - Real.exp (-c))) := by
  rw [continuacao_eq hc (cotaCoef_all W) one_ne_zero hM hF, Lc_um]
  change ‖(c : ℂ) * (1 + 1) * (∑' n, term W c n) -
    (c : ℂ) * (1 + 1) * ∑ n ∈ range N, term W c n‖ ≤ _
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, show (1 + 1 : ℂ) = (2 : ℂ) by norm_num, Complex.norm_two]
  have ht := mul_le_mul_of_nonneg_left (tail W hc N) (show 0 ≤ c * 2 by positivity)
  convert ht using 1
  field_simp

open ATK.PonteModularCurva32

theorem E32_central_tail (N : ℕ) :
    ‖Lcurva32 1 - (c32 : ℂ) * (1 + 1) *
      ∑ n ∈ range N, term ATK.CongruentCurve.E c32 n‖ ≤
      2 * (Real.exp (-c32) ^ N / (1 - Real.exp (-c32))) :=
  central_tail c32_pos ponteModular_curva32 existe_continuacao N

end ATK.BSDCentralValueTail

#print axioms ATK.BSDCentralValueTail.term_norm_le
#print axioms ATK.BSDCentralValueTail.tail
#print axioms ATK.BSDCentralValueTail.central_tail
#print axioms ATK.BSDCentralValueTail.E32_central_tail
