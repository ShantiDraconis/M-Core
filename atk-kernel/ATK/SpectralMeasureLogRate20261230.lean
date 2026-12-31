import ATK.SpectralLogRate20261230
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Filter Topology Set
namespace ATK.SpectralMeasureLogRate

noncomputable def laplace (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-x*t) ∂μ

theorem laplace_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {ell : ℝ}
    (h : ∀ᵐ x ∂μ,ell≤x) {t : ℝ} (ht : 0≤t) :
    Integrable (fun x : ℝ => Real.exp (-x*t)) μ := by
  apply Integrable.of_bound (by fun_prop) (Real.exp (-ell*t))
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hx ht]

theorem spectral_support_upper_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ell : ℝ} (h : ∀ᵐ x ∂μ,ell≤x) {t : ℝ} (ht : 0≤t) :
    laplace μ t ≤ μ.real univ * Real.exp (-ell*t) := by
  unfold laplace
  have hh := laplace_integrable μ h ht
  have hm : ∀ᵐ x ∂μ, Real.exp (-x*t) ≤ Real.exp (-ell*t) := by
    filter_upwards [h] with x hx
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hx ht]
  have hle := integral_mono_ae hh (integrable_const (Real.exp (-ell*t))) hm
  rw [integral_const,smul_eq_mul] at hle
  exact hle

theorem spectral_support_lower_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ell : ℝ} (h : ∀ᵐ x ∂μ,ell≤x) {t b : ℝ} (ht : 0≤t) :
    μ.real (Icc ell b) * Real.exp (-b*t) ≤ laplace μ t := by
  have hi := laplace_integrable μ h ht
  have hle : (∫ _ in Icc ell b, Real.exp (-b*t) ∂μ) ≤
      ∫ x in Icc ell b, Real.exp (-x*t) ∂μ := by
    apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Icc
    intro x hx
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hx.2 ht]
  rw [setIntegral_const,smul_eq_mul] at hle
  exact hle.trans (setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le))

theorem spectral_log_rate_eq_support_inf (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hne : μ.support.Nonempty) (hbd : BddBelow μ.support) :
    Tendsto (fun t : ℝ => -(Real.log (laplace μ t))/t) atTop (𝓝 (sInf μ.support)) := by
  let ell := sInf μ.support
  have hmem : ell ∈ μ.support := μ.isClosed_support.csInf_mem hne hbd
  have hsupport : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hae : ∀ᵐ x ∂μ,ell≤x := by
    filter_upwards [hsupport] with x hx
    exact csInf_le hbd hx
  have hb (ε : ℝ) (he : 0<ε) : 0< μ.real (Icc ell (ell+ε)) := by
    have hpos : 0 < μ (Iio (ell+ε)) :=
      (Measure.mem_support_iff_forall ell).mp hmem _ (Iio_mem_nhds (by linarith))
    have hle : μ (Iio (ell+ε)) ≤ μ (Icc ell (ell+ε)) :=
      measure_mono_ae (hae.mono (fun x hx hx' => ⟨hx,le_of_lt hx'⟩))
    exact ENNReal.toReal_pos (ne_of_gt (hpos.trans_le hle)) (measure_ne_top μ _)
  have hpos (t : ℝ) (ht : 0<t) : 0 < laplace μ t :=
    (mul_pos (hb 1 zero_lt_one) (Real.exp_pos _)).trans_le
      (spectral_support_lower_bound μ hae ht.le (b:=ell+1))
  have hmass : 0 < μ.real univ := by
    have hh := hb 1 zero_lt_one
    exact hh.trans_le (measureReal_mono (subset_univ _))
  exact ATK.SpectralLogRate.spectral_log_rate_of_bounds (laplace μ) ell (μ.real univ) hmass hpos
    (fun t ht => spectral_support_upper_bound μ hae ht.le)
    (fun ε he => ⟨μ.real (Icc ell (ell+ε)),hb ε he,
      fun t ht => spectral_support_lower_bound μ hae ht.le⟩)

#print axioms laplace_integrable
#print axioms spectral_support_upper_bound
#print axioms spectral_support_lower_bound
#print axioms spectral_log_rate_eq_support_inf
end ATK.SpectralMeasureLogRate
