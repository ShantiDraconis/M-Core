import ATK.MellinPlancherel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory FourierTransform Set Real
namespace ATK.MellinExactDomain
open ATK.MellinPlancherel

variable {f : ℝ → ℂ}

theorem mellin_critical_iff_lado :
    MellinConvergent f ((1 / 2 : ℝ) : ℂ) ↔ Integrable (lado f) := by
  rw [MellinConvergent, ← rexp_neg_image,
      integrableOn_image_iff_integrableOn_abs_deriv_smul
        MeasurableSet.univ rexp_neg_deriv rexp_neg_injOn,
      integrableOn_univ]
  apply integrable_congr
  refine ae_of_all _ fun x => ?_
  have hpos : 0 ≤ rexp (-x) := (Real.exp_pos _).le
  have hexp : ((1 / 2 : ℝ) : ℂ) - 1 = (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  simp only [Function.comp_apply, lado, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [hexp, ← Complex.ofReal_cpow hpos]
  simp only [smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem squared_energy_iff_lado :
    IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) ↔
      Integrable (fun u => ‖lado f u‖ ^ 2) := by
  rw [integrableOn_Ioi_iff]
  simp_rw [norm_sq_lado]

theorem lado_continuous (hf : Continuous f) : Continuous (lado f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (hf.comp (Real.continuous_exp.comp continuous_neg))

/-- All positive compact windows, not a cut-off assigned to a terminal zero. -/
theorem lado_compact {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ t ∉ Icc a b, f t = 0) : HasCompactSupport (lado f) := by
  have hb : 0 < b := ha.trans_le hab
  apply HasCompactSupport.intro (K := Icc (-Real.log b) (-Real.log a)) isCompact_Icc
  intro u hu
  have hn : rexp (-u) ∉ Icc a b := by
    intro h
    apply hu
    have h1 : Real.log a ≤ -u := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log ha]
      exact h.1
    have h2 : -u ≤ Real.log b := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hb]
      exact h.2
    exact ⟨by linarith, by linarith⟩
  simp [lado, hs _ hn]

set_option maxHeartbeats 1000000 in
theorem compact_window_guards {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hs : ∀ t ∉ Icc a b, f t = 0) :
    MellinConvergent f ((1 / 2 : ℝ) : ℂ) ∧
      IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) := by
  have hc := lado_continuous hf
  have hcs := lado_compact ha hab hs
  refine ⟨mellin_critical_iff_lado.mpr (hc.integrable_of_hasCompactSupport hcs),
    squared_energy_iff_lado.mpr ?_⟩
  have hc2 : Continuous (fun u => ‖lado f u‖ ^ 2) := hc.norm.pow 2
  have hs2 : HasCompactSupport (fun u => ‖lado f u‖ ^ 2) :=
    hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact hc2.integrable_of_hasCompactSupport hs2

theorem compact_window_plancherel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hs : ∀ t ∉ Icc a b, f t = 0) :
    ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 =
      (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin f (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 := by
  obtain ⟨h1,h2⟩ := compact_window_guards ha hab hf hs
  exact integral_norm_sq_eq_mellin h1 h2

noncomputable def tent (t : ℝ) : ℂ := (max 0 (1 - |t-2|) : ℝ)

theorem tent_continuous : Continuous tent := by
  unfold tent
  fun_prop

theorem tent_support : ∀ t ∉ Icc (1:ℝ) 3, tent t = 0 := by
  intro t ht
  have h : 1 ≤ |t-2| := by
    by_contra hn
    have ht' : |t-2| < 1 := lt_of_not_ge hn
    rw [abs_lt] at ht'
    apply ht
    exact ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  unfold tent
  rw [max_eq_left (by linarith : 1 - |t-2| ≤ 0)]
  simp

theorem tent_nonzero : tent 2 = 1 := by norm_num [tent]

theorem tent_guards :
    MellinConvergent tent ((1 / 2 : ℝ) : ℂ) ∧
      IntegrableOn (fun t => ‖tent t‖ ^ 2) (Ioi 0) :=
  compact_window_guards (by norm_num : 0 < (1:ℝ)) (by norm_num : (1:ℝ) ≤ 3)
    tent_continuous tent_support

theorem tent_original_replay :
    ∫ t in Ioi (0 : ℝ), ‖tent t‖ ^ 2 =
      (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin tent (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 :=
  integral_norm_sq_eq_mellin tent_guards.1 tent_guards.2

theorem tent_energy_exact :
    ∫ t in Ioi (0 : ℝ), ‖tent t‖ ^ 2 = (2 / 3 : ℝ) := by
  have hset : (∫ t in Ioi (0 : ℝ), ‖tent t‖ ^ 2) =
      ∫ t in Icc (1:ℝ) 3, ‖tent t‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases h : t ∈ Icc (1:ℝ) 3
    · have ht : t ∈ Ioi (0:ℝ) := by
        change 0 < t
        linarith [h.1]
      simp [Set.indicator_of_mem h, Set.indicator_of_mem ht]
    · have hz := tent_support t h
      by_cases ht : t ∈ Ioi (0:ℝ) <;> simp [h, ht, hz]
  have hc : Continuous (fun t => ‖tent t‖ ^ 2) := tent_continuous.norm.pow 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 1 2) (hc.intervalIntegrable (μ := volume) 2 3)
  have hleft : (∫ t : ℝ in 1..2, ‖tent t‖ ^ 2) = 1/3 := by
    calc
      _ = ∫ t : ℝ in 1..2, (t-1)^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
        have h1 : t-2 ≤ 0 := by linarith [ht.2]
        have h2 : 0 ≤ 1 - |t-2| := by rw [abs_of_nonpos h1]; linarith [ht.1]
        unfold tent
        simp only []
        rw [max_eq_right h2, Complex.norm_of_nonneg h2, abs_of_nonpos h1]
        ring
      _ = 1/3 := by
        rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2) 1, integral_pow]
        norm_num
  have hright : (∫ t : ℝ in 2..3, ‖tent t‖ ^ 2) = 1/3 := by
    calc
      _ = ∫ t : ℝ in 2..3, (3-t)^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 3)] at ht
        have h1 : 0 ≤ t-2 := by linarith [ht.1]
        have h2 : 0 ≤ 1 - |t-2| := by rw [abs_of_nonneg h1]; linarith [ht.2]
        unfold tent
        simp only []
        rw [max_eq_right h2, Complex.norm_of_nonneg h2, abs_of_nonneg h1]
        ring
      _ = 1/3 := by
        rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2) 3, integral_pow]
        norm_num
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3),
    ← hsplit, hleft, hright]
  norm_num

theorem tent_spectral_energy_exact :
    (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin tent (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 =
      (2/3 : ℝ) := tent_original_replay.symm.trans tent_energy_exact

theorem lado_measurable (hf : Measurable f) : Measurable (lado f) :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul
    (hf.comp (Real.measurable_exp.comp measurable_neg))

theorem lado_zero_below_log {b : ℝ} (hb : 0 < b)
    (hs : ∀ t, b ≤ t → f t = 0) {u : ℝ} (hu : u ≤ -Real.log b) :
    lado f u = 0 := by
  have ht : b ≤ rexp (-u) := by
    rw [← Real.exp_log hb]
    exact Real.exp_le_exp.mpr (by linarith)
  simp [lado, hs _ ht]

/-- Bounded measurable defects supported on a finite upper window, even with
oscillation and without continuity at the lower endpoint. -/
theorem bounded_window_guards {b M : ℝ} (hb : 0 < b)
    (hf : Measurable f) (hs : ∀ t, b ≤ t → f t = 0)
    (hbound : ∀ t, 0 < t → ‖f t‖ ≤ M) :
    MellinConvergent f ((1 / 2 : ℝ) : ℂ) ∧
      IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) := by
  have hm := lado_measurable hf
  have h1 : Integrable ((Ioi (-Real.log b)).indicator
      (fun u => M * rexp (-(1/2 : ℝ)*u))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) (-Real.log b)).const_mul M)
  have h2 : Integrable ((Ioi (-Real.log b)).indicator
      (fun u => M^2 * rexp (-u))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_Ioi (-Real.log b)).const_mul (M^2))
  refine ⟨mellin_critical_iff_lado.mpr (h1.mono' hm.aestronglyMeasurable ?_),
    squared_energy_iff_lado.mpr (h2.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_)⟩
  · refine ae_of_all _ fun u => ?_
    by_cases hu : u ∈ Ioi (-Real.log b)
    · rw [Set.indicator_of_mem hu, lado, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound _ (Real.exp_pos _)) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hu, lado_zero_below_log hb hs (le_of_not_gt hu), norm_zero]
  · refine ae_of_all _ fun u => ?_
    by_cases hu : u ∈ Ioi (-Real.log b)
    · rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (sq_nonneg _), norm_sq_lado, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbound _ (Real.exp_pos _)) 2) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hu, lado_zero_below_log hb hs (le_of_not_gt hu)]
      simp

theorem bounded_window_plancherel {b M : ℝ} (hb : 0 < b)
    (hf : Measurable f) (hs : ∀ t, b ≤ t → f t = 0)
    (hbound : ∀ t, 0 < t → ‖f t‖ ≤ M) :
    ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 =
      (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin f (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 := by
  obtain ⟨h1,h2⟩ := bounded_window_guards hb hf hs hbound
  exact integral_norm_sq_eq_mellin h1 h2

/-- Two-sided envelope: both absolute bounds, including the oriented inverse tail. -/
theorem inverse_tail_guards {M : ℝ}
    (hf : Measurable f)
    (hhead : ∀ t, 0 < t → ‖f t‖ ≤ M)
    (htail : ∀ t, 0 < t → ‖f t‖ ≤ M / t) :
    MellinConvergent f ((1 / 2 : ℝ) : ℂ) ∧
      IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) := by
  have hm := lado_measurable hf
  let p : ℝ → ℝ := (Ioi (0:ℝ)).indicator (fun u => M * rexp (-(1/2:ℝ)*u))
  let q : ℝ → ℝ := (Iic (0:ℝ)).indicator (fun u => M * rexp ((1/2:ℝ)*u))
  let p2 : ℝ → ℝ := (Ioi (0:ℝ)).indicator (fun u => M^2 * rexp (-u))
  let q2 : ℝ → ℝ := (Iic (0:ℝ)).indicator (fun u => M^2 * rexp u)
  have hp : Integrable p := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).const_mul M)
  have hq : Integrable q := (integrable_indicator_iff measurableSet_Iic).mpr
    ((integrableOn_exp_mul_Iic (by norm_num : 0<(1/2:ℝ)) 0).const_mul M)
  have hp2 : Integrable p2 := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_neg_Ioi 0).const_mul (M^2))
  have hq2 : Integrable q2 := (integrable_indicator_iff measurableSet_Iic).mpr
    ((integrableOn_exp_Iic 0).const_mul (M^2))
  have hpoint : ∀ u, ‖lado f u‖ ≤ p u + q u := by
    intro u
    rw [lado,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hu : 0 < u
    · simp [p,q,hu,not_le.mpr hu]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hhead _ (Real.exp_pos _)) (Real.exp_pos _).le
    · have hnu : u ≤ 0 := le_of_not_gt hu
      simp [p,q,hu,hnu]
      have hcalc : rexp (-(1/2:ℝ)*u) * ‖f (rexp (-u))‖ ≤ M * rexp ((1/2:ℝ)*u) := by
        calc rexp (-(1/2:ℝ)*u) * ‖f (rexp (-u))‖ ≤
            rexp (-(1/2:ℝ)*u) * (M / rexp (-u)) :=
              mul_le_mul_of_nonneg_left (htail _ (Real.exp_pos _)) (Real.exp_pos _).le
          _ = M * rexp ((1/2:ℝ)*u) := by
            rw [Real.exp_neg, div_inv_eq_mul, ← mul_assoc, mul_comm (rexp (-(1/2:ℝ)*u)) M,
              mul_assoc, ← Real.exp_add]
            congr 1
            ring
      simpa using hcalc

  refine ⟨mellin_critical_iff_lado.mpr ((hp.add hq).mono' hm.aestronglyMeasurable
    (ae_of_all _ hpoint)), squared_energy_iff_lado.mpr ?_⟩
  apply (hp2.add hq2).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (norm_nonneg (lado f u)) (hpoint u) 2
  refine h.trans_eq ?_
  by_cases hu : 0 < u
  · simp [p,q,p2,q2,hu,not_le.mpr hu,mul_pow]
    rw [← Real.exp_nat_mul]
    norm_num
    simp
  · have hnu : u ≤ 0 := le_of_not_gt hu
    simp [p,q,p2,q2,hu,hnu,mul_pow]
    rw [← Real.exp_nat_mul]
    norm_num
    simp

#print axioms inverse_tail_guards
#print axioms lado_measurable
#print axioms lado_zero_below_log
#print axioms bounded_window_guards
#print axioms bounded_window_plancherel
#print axioms tent_energy_exact
#print axioms tent_spectral_energy_exact
#print axioms mellin_critical_iff_lado
#print axioms squared_energy_iff_lado
#print axioms lado_continuous
#print axioms lado_compact
#print axioms compact_window_guards
#print axioms compact_window_plancherel
#print axioms tent_continuous
#print axioms tent_support
#print axioms tent_nonzero
#print axioms tent_guards
#print axioms tent_original_replay
end ATK.MellinExactDomain
