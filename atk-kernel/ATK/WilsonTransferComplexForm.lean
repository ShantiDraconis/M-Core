import ATK.WilsonTransferComplex

namespace ATK.WilsonTransferPositive
set_option maxHeartbeats 1200000
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal ComplexConjugate
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance complexFormMS : MeasurableSpace (SU N) := borel _
local instance complexFormMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

theorem Cbilinear_integrable (β : ℝ) (f g : CC) :
    Integrable (fun z : XX × XX => conj (f z.1) * g z.2 * (Kbar β z.1 z.2 : ℂ)) (μ.prod μ) := by
  have hfc : Integrable (fun v => conj (f v)) μ := by
    exact (RCLike.conjLIE (K := ℂ)).integrable_comp_iff.mpr (C2_integrable f)
  have hi : Integrable (fun z : XX × XX => conj (f z.1) * g z.2) (μ.prod μ) :=
    hfc.mul_prod (C2_integrable g)
  exact hi.mul_bdd (Complex.continuous_ofReal.measurable.comp (Kbar_measurable β)).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact Kbar_bound β z.1 z.2)

theorem CTlinear_form (β : ℝ) (f g : CC) :
    inner ℂ f (CTlinear β g) =
      ∫ z : XX × XX, conj (f z.1) * g z.2 * (Kbar β z.1 z.2 : ℂ) ∂(μ.prod μ) := by
  change inner ℂ f (CTlp β g) = _
  rw [MeasureTheory.L2.inner_def, integral_prod _ (Cbilinear_integrable β f g)]
  apply integral_congr_ae
  filter_upwards [CTlp_ae β g] with V h
  rw [RCLike.inner_apply', h]
  unfold Ctransfer
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by ring

theorem CTlinear_symmetric (β : ℝ) (f g : CC) :
    inner ℂ f (CTlinear β g) = inner ℂ (CTlinear β f) g := by
  rw [← inner_conj_symm (𝕜 := ℂ) (CTlinear β f) g, CTlinear_form, CTlinear_form, ← integral_conj]
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change conj (f z.2) * g z.1 * (Kbar β z.2 z.1 : ℂ) =
      conj (conj (g z.1) * f z.2 * (Kbar β z.1 z.2 : ℂ))
    rw [Kbar_symmetric β z.2 z.1]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring

theorem CTlinear_nonneg {β : ℝ} (hb : 0 ≤ β) (f : CC) :
    0 ≤ (inner ℂ f (CTlinear β f)).re := by
  rw [CTlinear_form]
  let F : XX × XX → ℂ := fun z => conj (f z.1) * f z.2 * (Kbar β z.1 z.2 : ℂ)
  have hF : Integrable F (μ.prod μ) := Cbilinear_integrable β f f
  change 0 ≤ (∫ z, F z ∂(μ.prod μ)).re
  rw [← show (∫ z, (F z).re ∂(μ.prod μ)) = (∫ z, F z ∂(μ.prod μ)).re from integral_re hF]
  let r : XX → ℝ := fun V => (f V).re
  let i : XX → ℝ := fun V => (f V).im
  have hr : Measurable r := Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable f).measurable
  have hi : Measurable i := Complex.continuous_im.measurable.comp (Lp.stronglyMeasurable f).measurable
  have hrI : Integrable r μ := (RCLike.reCLM (K := ℂ)).integrable_comp (C2_integrable f)
  have hiI : Integrable i μ := (RCLike.imCLM (K := ℂ)).integrable_comp (C2_integrable f)
  let R : XX × XX → ℝ := fun z => r z.1 * r z.2 * Kbar β z.1 z.2
  let I : XX × XX → ℝ := fun z => i z.1 * i z.2 * Kbar β z.1 z.2
  have hR : Integrable R (μ.prod μ) := (hrI.mul_prod hrI).mul_bdd
    (Kbar_measurable β).aestronglyMeasurable (ae_of_all _ fun z => Kbar_bound β z.1 z.2)
  have hI : Integrable I (μ.prod μ) := (hiI.mul_prod hiI).mul_bdd
    (Kbar_measurable β).aestronglyMeasurable (ae_of_all _ fun z => Kbar_bound β z.1 z.2)
  have he : (fun z => (F z).re) = fun z => R z + I z := by
    funext z
    dsimp [F,R,I,r,i]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [he, integral_add hR hI]
  exact add_nonneg (L1_form_nonneg_all hb hr hrI) (L1_form_nonneg_all hb hi hiI)

/-- Positive scalar normalization of the genuine complex transfer operator. -/
noncomputable def CTcontract (β : ℝ) : CC →L[ℂ] CC :=
  (Real.exp (-(|β| * stepBound d L N)) : ℂ) • CTlinear β

theorem CTcontract_positive {β : ℝ} (hb : 0 ≤ β) (f : CC) :
    0 ≤ (inner ℂ f (CTcontract β f)).re := by
  change 0 ≤ (inner ℂ f ((Real.exp (-(|β| * stepBound d L N)) : ℂ) • CTlinear β f)).re
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (Real.exp_nonneg _) (CTlinear_nonneg hb f)

theorem CTcontract_symmetric (β : ℝ) (f g : CC) :
    inner ℂ (CTcontract β f) g = inner ℂ f (CTcontract β g) := by
  change inner ℂ ((Real.exp (-(|β| * stepBound d L N)) : ℂ) • CTlinear β f) g =
    inner ℂ f ((Real.exp (-(|β| * stepBound d L N)) : ℂ) • CTlinear β g)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, CTlinear_symmetric]

theorem CTcontract_contractive (β : ℝ) (f : CC) : ‖CTcontract β f‖ ≤ ‖f‖ := by
  change ‖(Real.exp (-(|β| * stepBound d L N)) : ℂ) • CTlp β f‖ ≤ ‖f‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-(|β| * stepBound d L N)) *
      (Real.exp (|β| * stepBound d L N) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (CTlp_bound β f) (Real.exp_nonneg _)
    _ = ‖f‖ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

#print axioms Cbilinear_integrable
#print axioms CTlinear_form
#print axioms CTlinear_symmetric
#print axioms CTlinear_nonneg
#print axioms CTcontract_positive
#print axioms CTcontract_symmetric
#print axioms CTcontract_contractive
end ATK.WilsonTransferPositive
