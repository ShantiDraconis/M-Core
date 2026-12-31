import Mathlib

/-! Boundary factorization of the mixed site-reflection form.
The measures are probability measures, as the finite Wilson half/boundary
Haar products are. This is not a continuum reconstruction theorem. -/
open MeasureTheory Complex Filter Set
open scoped ComplexConjugate
namespace ATK.OSBoundaryForms

variable {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
variable (μ : Measure B) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable def amplitude (f : B × X → ℂ) (b : B) : ℂ :=
  ∫ x, f (b,x) ∂ν

noncomputable def mixed (f g : B × X → ℂ) : ℂ :=
  ∫ z : B × (X × X), conj (f (z.1,z.2.2)) * g (z.1,z.2.1) ∂(μ.prod (ν.prod ν))

theorem integrable_bounded {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure Y) [IsFiniteMeasure ρ] {f : Y → ℂ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    Integrable f ρ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (ae_of_all _ hb)

theorem amplitude_measurable {f : B × X → ℂ} (hf : Measurable f) :
    Measurable (amplitude ν f) := by
  have hs : StronglyMeasurable (Function.uncurry (fun b x => f (b,x))) := hf.stronglyMeasurable
  exact hs.integral_prod_right.measurable

theorem amplitude_bound {f : B × X → ℂ} {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) (b : B) :
    ‖amplitude ν f b‖ ≤ C := by
  unfold amplitude
  calc
    _ ≤ ∫ x, (C:ℝ) ∂ν := norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ fun x => hb (b,x))
    _ = C := by simp

theorem mixed_factorization {f g : B × X → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ z, ‖f z‖ ≤ C) (hd : ∀ z, ‖g z‖ ≤ D) :
    mixed μ ν f g = ∫ b, conj (amplitude ν f b) * amplitude ν g b ∂μ := by
  let J : B × (X × X) → ℂ := fun z => conj (f (z.1,z.2.2)) * g (z.1,z.2.1)
  have hm : Measurable J :=
    (Complex.continuous_conj.measurable.comp (hf.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul
      (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hi : Integrable J (μ.prod (ν.prod ν)) := by
    apply integrable_bounded _ hm (C := C*D)
    intro z
    unfold J
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hb _) (hd _) (norm_nonneg _) hC
  unfold mixed
  change ∫ z, J z ∂(μ.prod (ν.prod ν)) = _
  rw [integral_prod J hi]
  apply integral_congr_ae
  filter_upwards [] with b
  change (∫ z : X × X, conj (f (b,z.2))*g (b,z.1) ∂(ν.prod ν)) = _
  have he : (fun z : X × X => conj (f (b,z.2))*g (b,z.1)) =
      (fun z : X × X => g (b,z.1)*conj (f (b,z.2))) := by
    funext z
    ring
  rw [he,integral_prod_mul (fun x => g (b,x)) (fun x => conj (f (b,x))),integral_conj]
  unfold amplitude
  ring

theorem mixed_diagonal {f : B × X → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C) :
    (mixed μ ν f f).re = ∫ b, ‖amplitude ν f b‖^2 ∂μ := by
  rw [mixed_factorization μ ν hf hf hC hC hb hb]
  have hm := amplitude_measurable ν hf
  have hi : Integrable (fun b => conj (amplitude ν f b)*amplitude ν f b) μ := by
    apply integrable_bounded _ ((Complex.continuous_conj.measurable.comp hm).mul hm) (C := C*C)
    intro b
    change ‖conj (amplitude ν f b)*amplitude ν f b‖ ≤ C*C
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (amplitude_bound ν hb b) (amplitude_bound ν hb b) (norm_nonneg _) hC
  rw [← RCLike.re_eq_complex_re, ← integral_re hi]
  apply integral_congr_ae
  filter_upwards [] with b
  rw [Complex.conj_mul']
  rw [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem mixed_nonnegative {f : B × X → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C) :
    0 ≤ (mixed μ ν f f).re := by
  rw [mixed_diagonal μ ν hf hC hb]
  exact integral_nonneg (fun b => sq_nonneg _)

theorem mixed_null_iff {f : B × X → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C) :
    (mixed μ ν f f).re = 0 ↔ amplitude ν f =ᶠ[ae μ] 0 := by
  rw [mixed_diagonal μ ν hf hC hb]
  have hm := amplitude_measurable ν hf
  have hi : Integrable (fun b => ‖amplitude ν f b‖^2) μ := by
    apply Integrable.mono' (integrable_const (C^2)) (hm.norm.pow_const 2).aestronglyMeasurable
    apply ae_of_all _
    intro b
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (amplitude_bound ν hb b) 2
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b => sq_nonneg _) hi]
  constructor
  · intro h
    filter_upwards [h] with b hb'
    change ‖amplitude ν f b‖^2 = 0 at hb'
    change amplitude ν f b = 0
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hb')
  · intro h
    filter_upwards [h] with b hb'
    change amplitude ν f b = 0 at hb'
    simp [hb']

theorem null_annihilates {f g : B × X → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ z, ‖f z‖ ≤ C) (hd : ∀ z, ‖g z‖ ≤ D)
    (hzero : (mixed μ ν f f).re = 0) :
    mixed μ ν f g = 0 := by
  rw [mixed_factorization μ ν hf hg hC hD hb hd]
  have hz := (mixed_null_iff μ ν hf hC hb).mp hzero
  calc
    _ = ∫ b : B, (0:ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz] with b hb'
      change amplitude ν f b = 0 at hb'
      simp [hb']
    _ = 0 := integral_zero _ _

end ATK.OSBoundaryForms
#print axioms ATK.OSBoundaryForms.amplitude
#print axioms ATK.OSBoundaryForms.mixed
#print axioms ATK.OSBoundaryForms.integrable_bounded
#print axioms ATK.OSBoundaryForms.amplitude_measurable
#print axioms ATK.OSBoundaryForms.amplitude_bound
#print axioms ATK.OSBoundaryForms.mixed_factorization
#print axioms ATK.OSBoundaryForms.mixed_diagonal
#print axioms ATK.OSBoundaryForms.mixed_nonnegative
#print axioms ATK.OSBoundaryForms.mixed_null_iff
#print axioms ATK.OSBoundaryForms.null_annihilates
