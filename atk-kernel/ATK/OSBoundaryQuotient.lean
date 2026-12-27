import ATK.OSBoundaryForms

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate
namespace ATK.OSBoundaryForms
variable {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
variable (μ : Measure B) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem amplitude_add {f g : B × X → ℂ}
    (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ C) (hd : ∀ z, ‖g z‖ ≤ D) (b : B) :
    amplitude ν (fun z => f z + g z) b = amplitude ν f b + amplitude ν g b := by
  unfold amplitude
  exact integral_add
    (integrable_bounded ν (hf.comp (measurable_const.prodMk measurable_id)) (fun x => hb (b,x)))
    (integrable_bounded ν (hg.comp (measurable_const.prodMk measurable_id)) (fun x => hd (b,x)))

theorem amplitude_smul (c : ℂ) (f : B × X → ℂ) (b : B) :
    amplitude ν (fun z => c*f z) b = c*amplitude ν f b :=
  integral_const_mul _ _

theorem mixed_congr {f g f' g' : B × X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    {C D C' D' : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hC' : 0 ≤ C') (hD' : 0 ≤ D')
    (hb : ∀ z, ‖f z‖ ≤ C) (hd : ∀ z, ‖g z‖ ≤ D)
    (hb' : ∀ z, ‖f' z‖ ≤ C') (hd' : ∀ z, ‖g' z‖ ≤ D')
    (he : amplitude ν f =ᶠ[ae μ] amplitude ν f')
    (he' : amplitude ν g =ᶠ[ae μ] amplitude ν g') :
    mixed μ ν f g = mixed μ ν f' g' := by
  rw [mixed_factorization μ ν hf hg hC hD hb hd,
      mixed_factorization μ ν hf' hg' hC' hD' hb' hd']
  apply integral_congr_ae
  filter_upwards [he,he'] with b h1 h2
  rw [h1,h2]

theorem mixed_cauchy_schwarz {f g : B × X → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ z, ‖f z‖ ≤ C) (hd : ∀ z, ‖g z‖ ≤ D) :
    ‖mixed μ ν f g‖^2 ≤ (mixed μ ν f f).re * (mixed μ ν g g).re := by
  let A := amplitude ν f
  let G := amplitude ν g
  have hA : MemLp A (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (amplitude_measurable ν hf).aestronglyMeasurable C (ae_of_all _ (amplitude_bound ν hb))
  have hG : MemLp G (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (amplitude_measurable ν hg).aestronglyMeasurable D (ae_of_all _ (amplitude_bound ν hd))
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hA hG
  rw [show (1 / (2:ℝ)) = (1/2:ℝ) by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simp only [Real.rpow_two] at h
  have hbound : ‖mixed μ ν f g‖ ≤ Real.sqrt (∫ b, ‖A b‖^2 ∂μ) *
      Real.sqrt (∫ b, ‖G b‖^2 ∂μ) := by
    rw [mixed_factorization μ ν hf hg hC hD hb hd]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [A,G,norm_mul,Complex.norm_conj] using h
  have hA0 : 0 ≤ ∫ b, ‖A b‖^2 ∂μ := integral_nonneg (fun b => sq_nonneg _)
  have hG0 : 0 ≤ ∫ b, ‖G b‖^2 ∂μ := integral_nonneg (fun b => sq_nonneg _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [mul_pow, Real.sq_sqrt hA0,Real.sq_sqrt hG0] at hs
  rw [mixed_diagonal μ ν hf hC hb,mixed_diagonal μ ν hg hD hd]
  exact hs

end ATK.OSBoundaryForms
#print axioms ATK.OSBoundaryForms.amplitude_add
#print axioms ATK.OSBoundaryForms.amplitude_smul
#print axioms ATK.OSBoundaryForms.mixed_congr
#print axioms ATK.OSBoundaryForms.mixed_cauchy_schwarz
