import ATK.AtaqueBSD

open Complex
open ATK.LigacaoBSD ATK.LigacaoBSDTestes
open scoped Real

namespace ATK.AtaqueBSD

/-- Exact analytic threshold for the geometric-tail criterion. -/
theorem exp_neg_lt_half_iff (c : ℝ) :
    Real.exp (-c) < 1/2 ↔ Real.log 2 < c := by
  rw [← Real.lt_log_iff_exp_lt (by norm_num : 0 < (1/2:ℝ)), one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

noncomputable def conductorScale (N : ℕ) : ℝ := 2 * Real.pi / Real.sqrt N

theorem conductorScale_pos {N : ℕ} (hN : 0 < N) : 0 < conductorScale N := by
  unfold conductorScale
  exact div_pos (by positivity) (Real.sqrt_pos.2 (by exact_mod_cast hN))

/-- Among positive integers the sufficient exponential threshold holds exactly through 82.
This is a criterion for the original series estimate, not a characterization of L-value zeros. -/
theorem conductor_threshold_iff {N : ℕ} (hN : 0 < N) :
    Real.exp (-conductorScale N) < 1/2 ↔ N ≤ 82 := by
  rw [exp_neg_lt_half_iff, conductorScale,
    lt_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hN))]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hp := Real.pi_gt_d6
  have hP := Real.pi_lt_d6
  constructor
  · intro h
    by_contra hn
    have hn' : (83:ℝ) ≤ N := by exact_mod_cast (show 83 ≤ N by omega)
    have hs : (9.1:ℝ) < Real.sqrt N := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hm : (0.6931471803:ℝ) * 9.1 < Real.log 2 * Real.sqrt N :=
      mul_lt_mul hlo hs.le (by norm_num) hl.le
    linarith
  · intro hn
    have hn' : (N:ℝ) ≤ 82 := by exact_mod_cast hn
    have hs : Real.sqrt N < (9.056:ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
    have hsn := Real.sqrt_nonneg (N:ℝ)
    have hm : Real.log 2 * Real.sqrt N < (0.6931471808:ℝ) * 9.056 :=
      mul_lt_mul hhi hs.le (Real.sqrt_pos.2 (by exact_mod_cast hN)) (by norm_num)
    linarith

/-- Actual, original series consumer, with the coefficient and exponential parameters supplied. -/
theorem serie_re_pos_conductor {N : ℕ} (hN : 0 < N) (hN82 : N ≤ 82)
    (W : WeierstrassCurve ℚ) :
    0 < (∑' n : ℕ, coef W n *
      ((Real.exp (-(conductorScale N * n)) / (conductorScale N * n) : ℝ) : ℂ)).re :=
  serie_re_pos (conductorScale_pos hN) (cotaCoef_all W) ((conductor_threshold_iff hN).2 hN82)

/-- One remaining independent modular bridge, not a proof of that bridge. -/
theorem L1_ne_zero_conductor {N : ℕ} (hN : 0 < N) (hN82 : N ≤ 82)
    {W : WeierstrassCurve ℚ} (hM : PonteModular W (conductorScale N) 1)
    {G : ℂ → ℂ} (hG : ATK.LigacaoBSD.Continuacao W G) : G 1 ≠ 0 :=
  L1_ne_zero (conductorScale_pos hN) (cotaCoef_all W)
    ((conductor_threshold_iff hN).2 hN82) hM hG

theorem bsd_posto_curva32_sem_cota
    (hM : PonteModular ATK.CongruentCurve.E c32 1)
    {G : ℂ → ℂ} (hG : ATK.LigacaoBSD.Continuacao ATK.CongruentCurve.E G) :
    G 1 ≠ 0 ∧ analyticOrderAt G 1 = ATK.LigacaoBSD.postoMW ATK.CongruentCurve.E :=
  bsd_posto_curva32 hM (cotaCoef_all _) hG

end ATK.AtaqueBSD

#print axioms ATK.AtaqueBSD.exp_neg_lt_half_iff
#print axioms ATK.AtaqueBSD.conductorScale_pos
#print axioms ATK.AtaqueBSD.conductor_threshold_iff
#print axioms ATK.AtaqueBSD.serie_re_pos_conductor
#print axioms ATK.AtaqueBSD.L1_ne_zero_conductor
#print axioms ATK.AtaqueBSD.bsd_posto_curva32_sem_cota
