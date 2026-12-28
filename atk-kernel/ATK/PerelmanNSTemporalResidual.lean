import ATK.PerelmanNSWeightedGain
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact minimum for the signed residual. The zero-enstrophy branch is
explicit; the energy measure transport is an iff, not a proof of the
nonlinear integrability premise. -/
noncomputable section
open MeasureTheory Filter
namespace ATK.PerelmanNSTemporalResidual
open ATK.PerelmanNSFieldReplay

def residual (θ ν y z S : ℝ) : ℝ := max (S-θ*ν*z) 0

def residualA (θ ν y z S : ℝ) : ℝ := residual θ ν y z S / y

def residualH (θ ν y z S : ℝ) : ℝ := residual θ ν y z S / y^2

theorem residual_nonneg (θ ν y z S : ℝ) : 0 ≤ residual θ ν y z S := le_max_right _ _

theorem residualA_nonneg (θ ν y z S : ℝ) (hy : 0 ≤ y) :
    0 ≤ residualA θ ν y z S := div_nonneg (residual_nonneg ..) hy

theorem residualH_nonneg (θ ν y z S : ℝ) :
    0 ≤ residualH θ ν y z S := div_nonneg (residual_nonneg ..) (sq_nonneg _)

theorem residualA_zero (θ ν z S : ℝ) : residualA θ ν 0 z S = 0 := by
  simp [residualA]

/-- The minimal coefficient fills the inequality only if the physical
zero-vorticity branch supplies the required residual bound. -/
theorem residualA_bound (θ ν y z S : ℝ) (hy : 0 ≤ y)
    (hzero : y = 0 → S ≤ θ*ν*z) :
    S ≤ θ*ν*z + residualA θ ν y z S*y := by
  by_cases h : y = 0
  · subst y
    simpa using hzero rfl
  · unfold residualA residual
    rw [div_mul_cancel₀ _ h]
    have hh := le_max_left (S-θ*ν*z) 0
    linarith

theorem residualA_minimal (θ ν y z S a : ℝ) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hS : S ≤ θ*ν*z + a*y) : residualA θ ν y z S ≤ a := by
  by_cases h : y = 0
  · subst y; simpa [residualA] using ha
  · unfold residualA residual
    rw [div_le_iff₀ (lt_of_le_of_ne hy (Ne.symm h))]
    exact max_le (by linarith) (mul_nonneg ha hy)

/-- All branches are included in the exact identity. -/
theorem residual_factorization (θ ν y z S : ℝ) :
    residualA θ ν y z S = y*residualH θ ν y z S := by
  by_cases h : y = 0
  · simp [h, residualA, residualH]
  · unfold residualA residualH
    field_simp

def minimalA (d : EnstrophyState) (θ : ℝ) (t : ℝ) : ℝ :=
  residualA θ ν (d.y t) (d.z t) (d.stretch t)

def normalizedH (d : EnstrophyState) (θ : ℝ) (t : ℝ) : ℝ :=
  residualH θ ν (d.y t) (d.z t) (d.stretch t)

def energyMeasure (μ : Measure ℝ) (d : EnstrophyState) : Measure ℝ :=
  μ.withDensity (fun t => ENNReal.ofReal (d.y t))

theorem energyMeasure_finite (μ : Measure ℝ) (d : EnstrophyState)
    (hy : Integrable d.y μ) : IsFiniteMeasure (energyMeasure μ d) :=
  isFiniteMeasure_withDensity_ofReal hy.2

theorem temporal_factorization (d : EnstrophyState) (θ : ℝ) (t : ℝ) :
    minimalA d θ t = d.y t * normalizedH d θ t :=
  residual_factorization _ _ _ _ _

theorem temporal_integrable_iff (μ : Measure ℝ) (d : EnstrophyState) (θ : ℝ)
    (hyMeas : Measurable d.y) :
    Integrable (normalizedH d θ) (energyMeasure μ d) ↔
      Integrable (minimalA d θ) μ := by
  have hf : Measurable (fun t => ENNReal.ofReal (d.y t)) := ENNReal.measurable_ofReal.comp hyMeas
  have hflt : ∀ᵐ t ∂μ, ENNReal.ofReal (d.y t) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun t => (ENNReal.ofReal (d.y t)).toReal • normalizedH d θ t) = minimalA d θ := by
    funext t
    rw [ENNReal.toReal_ofReal (d.hy t), smul_eq_mul, temporal_factorization]
  unfold energyMeasure
  rw [integrable_withDensity_iff_integrable_smul' hf hflt, he]

theorem temporal_integral_identity (μ : Measure ℝ) (d : EnstrophyState) (θ : ℝ)
    (hyMeas : Measurable d.y) :
    (∫ t, normalizedH d θ t ∂energyMeasure μ d) = ∫ t, minimalA d θ t ∂μ := by
  have hf : Measurable (fun t => ENNReal.ofReal (d.y t)) := ENNReal.measurable_ofReal.comp hyMeas
  have hflt : ∀ᵐ t ∂μ, ENNReal.ofReal (d.y t) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold energyMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf hflt]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change (ENNReal.ofReal (d.y t)).toReal • normalizedH d θ t = minimalA d θ t
    rw [ENNReal.toReal_ofReal (d.hy t), smul_eq_mul, temporal_factorization]

theorem energy_control_of_H (μ : Measure ℝ) (d : EnstrophyState) (θ K : ℝ)
    (hK : 0 ≤ K) (hy : Integrable d.y μ)
    (haMeas : AEStronglyMeasurable (minimalA d θ) μ)
    (hH : ∀ᵐ t ∂μ, normalizedH d θ t ≤ K) :
    Integrable (minimalA d θ) μ ∧
      (∫ t, minimalA d θ t ∂μ) ≤ K*(∫ t, d.y t ∂μ) := by
  have hnonneg (t : ℝ) : 0 ≤ minimalA d θ t :=
    residualA_nonneg _ _ _ _ _ (d.hy t)
  have hbound : ∀ᵐ t ∂μ, minimalA d θ t ≤ K*d.y t := by
    filter_upwards [hH] with t ht
    rw [temporal_factorization, mul_comm (d.y t)]
    exact mul_le_mul_of_nonneg_right ht (d.hy t)
  have hi : Integrable (minimalA d θ) μ := by
    apply (hy.const_mul K).mono' haMeas
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
    exact ht
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi (hy.const_mul K) hbound

/-- Historical exact field with the minimal coefficient. No independent
integrability result is hidden in the structure. -/
def depletion_of_minimalA (d : EnstrophyState) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ha : ∀ t, d.a t = minimalA d θ t)
    (hzero : ∀ t, d.y t = 0 → d.stretch t ≤ θ*ν*d.z t)
    (hbalance : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t) :
    SignedDepletion d where
  θValue := θ
  hθ0 := hθ0
  hθ1 := hθ1
  balance := hbalance
  stretching := fun t => by
    rw [ha]
    exact residualA_bound _ _ _ _ _ (d.hy t) (hzero t)

theorem signed_positive_negative (b : ℝ) : max b 0 - max (-b) 0 = b := by
  by_cases h : 0 ≤ b
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have hh : b ≤ 0 := le_of_not_ge h
    simp [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh)]

theorem log_enstrophy_derivative (d : EnstrophyState) (δ t : ℝ)
    (hδ : 0 < δ) (hderiv : HasDerivAt d.y (d.yDerivative t) t)
    (hbalance : d.yDerivative t / 2 + ν*d.z t = d.stretch t) :
    HasDerivAt (fun s => Real.log (d.y s+δ))
      (2*(d.stretch t-ν*d.z t)/(d.y t+δ)) t := by
  have hd := (hderiv.add_const δ).log (by linarith [d.hy t] : d.y t+δ ≠ 0)
  convert hd using 1
  congr 1
  linarith

def signedResidual (d : EnstrophyState) (δ t : ℝ) : ℝ :=
    (d.stretch t-ν*d.z t)/(d.y t+δ)

theorem signed_log_reconstruction (d : EnstrophyState) (δ t : ℝ)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt d.y (d.yDerivative s) s)
    (hbal : ∀ s ∈ Set.Icc 0 t, d.yDerivative s / 2 + ν*d.z s = d.stretch s)
    (hint : IntervalIntegrable (signedResidual d δ) volume 0 t) :
    d.y t+δ = (d.y 0+δ)*Real.exp (2*∫ s in 0..t, signedResidual d δ s) := by
  have hF : (∫ s in 0..t, 2*signedResidual d δ s) =
      Real.log (d.y t+δ)-Real.log (d.y 0+δ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have h := log_enstrophy_derivative d δ s hδ (hderiv s hs) (hbal s hs)
      convert h using 1
      unfold signedResidual
      ring
    · exact hint.const_mul 2
  rw [intervalIntegral.integral_const_mul] at hF
  have hlog : Real.log (d.y t+δ) = Real.log (d.y 0+δ) +
      2*∫ s in 0..t, signedResidual d δ s := by linarith only [hF]
  calc
    d.y t+δ = Real.exp (Real.log (d.y t+δ)) := (Real.exp_log (by linarith [d.hy t])).symm
    _ = (d.y 0+δ)*Real.exp (2*∫ s in 0..t, signedResidual d δ s) := by
      rw [hlog, Real.exp_add, Real.exp_log (by linarith [d.hy 0])]

theorem signed_log_bound (d : EnstrophyState) (δ t M : ℝ)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt d.y (d.yDerivative s) s)
    (hbal : ∀ s ∈ Set.Icc 0 t, d.yDerivative s / 2 + ν*d.z s = d.stretch s)
    (hint : IntervalIntegrable (signedResidual d δ) volume 0 t)
    (hM : (∫ s in 0..t, signedResidual d δ s) ≤ M) :
    d.y t ≤ (d.y 0+δ)*Real.exp (2*M)-δ := by
  have hr := signed_log_reconstruction d δ t hδ ht hderiv hbal hint
  have he := Real.exp_le_exp.mpr (show
    2*∫ s in 0..t, signedResidual d δ s ≤ 2*M by linarith)
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ d.y 0+δ by linarith [d.hy 0])
  linarith only [hr, hmul]

/-- Energy-log identity on an interval where E is positive. -/
theorem energy_log_integral (E y : ℝ → ℝ) (ν₀ t : ℝ) (hν : 0 < ν₀) (ht : 0 ≤ t)
    (hE : ∀ s ∈ Set.Icc 0 t, 0 < E s)
    (hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt E (-2*ν₀*y s) s)
    (hint : IntervalIntegrable (fun s => y s/E s) volume 0 t) :
    (∫ s in 0..t, y s/E s) =
      (Real.log (E 0)-Real.log (E t))/(2*ν₀) := by
  have hF : (∫ s in 0..t, (-2*ν₀)*(y s/E s)) = Real.log (E t)-Real.log (E 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have h := (hderiv s hs).log (hE s hs).ne'
      convert h using 1 <;> ring
    · exact hint.const_mul _
  rw [intervalIntegral.integral_const_mul] at hF
  apply (eq_div_iff (by positivity : (2*ν₀) ≠ 0)).mpr
  linarith only [hF]

end ATK.PerelmanNSTemporalResidual
#print axioms ATK.PerelmanNSTemporalResidual.residualA_bound
#print axioms ATK.PerelmanNSTemporalResidual.residualA_minimal
#print axioms ATK.PerelmanNSTemporalResidual.residual_factorization
#print axioms ATK.PerelmanNSTemporalResidual.energyMeasure_finite
#print axioms ATK.PerelmanNSTemporalResidual.temporal_integrable_iff
#print axioms ATK.PerelmanNSTemporalResidual.temporal_integral_identity
#print axioms ATK.PerelmanNSTemporalResidual.energy_control_of_H
#print axioms ATK.PerelmanNSTemporalResidual.depletion_of_minimalA
#print axioms ATK.PerelmanNSTemporalResidual.signed_positive_negative
#print axioms ATK.PerelmanNSTemporalResidual.log_enstrophy_derivative

#print axioms ATK.PerelmanNSTemporalResidual.signed_log_reconstruction
#print axioms ATK.PerelmanNSTemporalResidual.signed_log_bound
#print axioms ATK.PerelmanNSTemporalResidual.energy_log_integral
