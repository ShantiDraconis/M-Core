import ATK.WilsonGaugeMean

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance totalPosMS : MeasurableSpace (SU N) := borel _
local instance totalPosMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "LL" => Lp ℝ 2 (μ (d := d) (L := L) (N := N))

theorem L1_form_eq_iterated (β : ℝ) {f : XX → ℝ} (hi : Integrable f μ) :
    (∫ z : XX × XX, f z.1 * f z.2 * Kbar β z.1 z.2 ∂(μ.prod μ)) =
      ∫ V, f V * transfer β f V ∂μ := by
  have hInt : Integrable (fun z : XX × XX => f z.1 * f z.2 * Kbar β z.1 z.2) (μ.prod μ) :=
    (hi.mul_prod hi).mul_bdd (Kbar_measurable β).aestronglyMeasurable (ae_of_all _ fun z => Kbar_bound β z.1 z.2)
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  refine ae_of_all _ fun V => ?_
  change (∫ W : XX, f V * f W * Kbar β V W ∂μ) = f V * transfer β f V
  unfold transfer
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by ring

theorem L1_form_nonneg_all {β : ℝ} (hb : 0 ≤ β)
    {f : XX → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    0 ≤ ∫ z, f z.1 * f z.2 * Kbar β z.1 z.2 ∂(μ.prod μ) := by
  rw [L1_form_eq_iterated β hi, transfer_quadratic_mean_eq hf hi β]
  rw [← L1_form_eq_iterated β (gaugeMean_integrable hf hi)]
  exact L1_form_nonneg hb (gaugeMean_measurable hf) (gaugeMean_integrable hf hi)
    (fun b V => gaugeMean_invariant f b V)

theorem Tlinear_nonneg_all {β : ℝ} (hb : 0 ≤ β) (f : LL) :
    0 ≤ inner ℝ f (Tlinear β f) := by
  rw [Tlinear_form]
  exact L1_form_nonneg_all hb (Lp.stronglyMeasurable f).measurable (L2_integrable f)

/-- Explicit positive scalar normalization, not a claim about the ground-state eigenvalue. -/
noncomputable def Tcontract (β : ℝ) : LL →L[ℝ] LL :=
  Real.exp (-(|β| * stepBound d L N)) • Tlinear β

theorem Tcontract_positive {β : ℝ} (hb : 0 ≤ β) (f : LL) :
    0 ≤ inner ℝ f (Tcontract β f) := by
  change 0 ≤ inner ℝ f (Real.exp (-(|β| * stepBound d L N)) • Tlinear β f)
  rw [real_inner_smul_right]
  exact mul_nonneg (Real.exp_nonneg _) (Tlinear_nonneg_all hb f)

theorem Tcontract_symmetric (β : ℝ) (f g : LL) :
    inner ℝ (Tcontract β f) g = inner ℝ f (Tcontract β g) := by
  change inner ℝ (Real.exp (-(|β| * stepBound d L N)) • Tlinear β f) g =
    inner ℝ f (Real.exp (-(|β| * stepBound d L N)) • Tlinear β g)
  rw [real_inner_smul_left, real_inner_smul_right, Tlinear_symmetric]

theorem Tcontract_contractive (β : ℝ) (f : LL) : ‖Tcontract β f‖ ≤ ‖f‖ := by
  change ‖Real.exp (-(|β| * stepBound d L N)) • Tlp β f‖ ≤ ‖f‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-(|β| * stepBound d L N)) *
      (Real.exp (|β| * stepBound d L N) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (Tlp_bound β f) (Real.exp_nonneg _)
    _ = ‖f‖ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

#print axioms L1_form_eq_iterated
#print axioms L1_form_nonneg_all
#print axioms Tlinear_nonneg_all
#print axioms Tcontract_positive
#print axioms Tcontract_symmetric
#print axioms Tcontract_contractive
end ATK.WilsonTransferPositive
