import ATK.EspectralDN
import ATK.MellinExactDomain

open MeasureTheory Set Real FourierTransform
namespace ATK.ResidualMellinGuards
open ATK.Conditional.Riemann ATK.RiemannFaithful ATK.BaezDuarteBridge
open ATK.MellinExactDomain

noncomputable def residualBound {N : ℕ} (c : Fin N → ℝ) : ℝ :=
  1 + ∑ k : Fin N, |c k|

theorem residualBound_pos {N : ℕ} (c : Fin N → ℝ) : 0 < residualBound c := by
  unfold residualBound
  have h : 0 ≤ ∑ k : Fin N, |c k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  linarith

theorem res_measurable {N : ℕ} (c : Fin N → ℝ) : Measurable (res c) := by
  unfold res
  exact measurable_chi.sub (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_rho _))

theorem res_head_bound {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    |res c t| ≤ residualBound c := by
  have h := abs_sum_le c t 1 fun k => by
    rw [abs_of_nonneg (rho_nonneg _ _)]
    exact rho_le_one _ _
  obtain ⟨h1,h2⟩ := abs_le.mp h
  unfold res residualBound
  simp only [mul_one] at h1 h2
  exact abs_le.mpr ⟨by linarith [chi_nonneg t],by linarith [chi_le_one t]⟩

theorem res_inverse_bound {N : ℕ} (c : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    |res c t| ≤ residualBound c / t := by
  by_cases h : t ≤ 1
  · refine (res_head_bound c t).trans ?_
    rw [le_div_iff₀ ht]
    nlinarith [residualBound_pos c]
  · have ht1 : 1 < t := lt_of_not_ge h
    have hs := abs_sum_le c t (1/t) fun k => by
      rw [abs_of_nonneg (rho_nonneg _ _)]
      exact rho_le_inv (Nat.succ_pos _) ht
    unfold res residualBound
    rw [chi_of_gt_one ht1,zero_sub,abs_neg]
    refine hs.trans ?_
    rw [mul_one_div]
    gcongr
    linarith

/-- Exact producers for the original two general Mellin hypotheses on every
    finite coefficient vector of the genuine Báez–Duarte residual. -/
theorem residual_guards {N : ℕ} (c : Fin N → ℝ) :
    MellinConvergent (fun t => ((res c t : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) ∧
      IntegrableOn (fun t => ‖((res c t : ℝ) : ℂ)‖ ^ 2) (Ioi 0) := by
  apply inverse_tail_guards (M := residualBound c)
  · exact Complex.continuous_ofReal.measurable.comp (res_measurable c)
  · intro t _
    simpa [Complex.norm_real,Real.norm_eq_abs] using res_head_bound c t
  · intro t ht
    simpa [Complex.norm_real,Real.norm_eq_abs] using res_inverse_bound c ht

theorem original_lado_consumer {N : ℕ} (c : Fin N → ℝ) :
    Integrable (ATK.MellinPlancherel.lado (fun t => ((res c t : ℝ) : ℂ))) :=
  ATK.MellinPlancherel.integrable_lado (residual_guards c).1

theorem original_plancherel_consumer {N : ℕ} (c : Fin N → ℝ) :
    ∫ t in Ioi (0 : ℝ), ‖((res c t : ℝ) : ℂ)‖ ^ 2 =
      (2 * π)⁻¹ * ∫ τ : ℝ,
        ‖mellin (fun t => ((res c t : ℝ) : ℂ)) (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 :=
  ATK.MellinPlancherel.integral_norm_sq_eq_mellin (residual_guards c).1 (residual_guards c).2

theorem genuine_spectral_consumer {N : ℕ} (c : Fin N → ℝ) :
    residualSq N c = (2 * π)⁻¹ * ∫ τ : ℝ, ATK.EspectralDN.espectro c τ := by
  have h := original_plancherel_consumer c
  have hL : ∫ t in Ioi (0 : ℝ), ‖((res c t : ℝ) : ℂ)‖ ^ 2 = residualSq N c := by
    rw [residualSq_eq_res]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [Complex.norm_real, sq_abs]
  have hR : ∀ τ : ℝ, ‖mellin (fun t => ((res c t : ℝ) : ℂ)) (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 =
      ATK.EspectralDN.espectro c τ := by
    intro τ
    have hre : (1 / 2 + ((τ : ℂ)) * Complex.I).re = 1 / 2 := by simp
    rw [(ATK.EspectralDN.mellin_res_geral c (by rw [hre]; norm_num) (by rw [hre]; norm_num)).2]
    rfl
  rw [← hL,h]
  congr 2
  funext τ
  exact hR τ

#print axioms residualBound_pos
#print axioms res_measurable
#print axioms res_head_bound
#print axioms res_inverse_bound
#print axioms residual_guards
#print axioms original_lado_consumer
#print axioms original_plancherel_consumer
#print axioms genuine_spectral_consumer
end ATK.ResidualMellinGuards
