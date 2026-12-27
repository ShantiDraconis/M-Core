import ATK.WilsonTransferKernel

namespace ATK.WilsonTransferPositive
set_option maxHeartbeats 1200000
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Finset
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local instance : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance

local notation "XX" => X (d := d) (L := L) (N := N)
local notation "HH" => H (d := d) (L := L) (N := N)

theorem Kbar_measurable (β : ℝ) :
    Measurable (fun z : XX × XX => Kbar β z.1 z.2) := by
  exact (K_joint_measurable (d := d) (L := L) (N := N) β).stronglyMeasurable.integral_prod_left'.measurable

theorem Kbar_bound (β : ℝ) (V W : XX) :
    |Kbar β V W| ≤ Real.exp (|β| * stepBound d L N) := by
  unfold Kbar
  calc
    |∫ h : HH, K β h V W ∂η| ≤ ∫ h : HH, |K β h V W| ∂η := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := η) (fun h : HH => K β h V W)
    _ ≤ ∫ _ : HH, Real.exp (|β| * stepBound d L N) ∂η :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) (ae_of_all _ fun h => K_bound β h V W)
    _ = _ := by simp

theorem Kbar_form_nonneg {β : ℝ} (hb : 0 ≤ β)
    {f : XX → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ x, |f x| ≤ C) (hinv : ∀ g V, f (acaoP g V) = f V) :
    0 ≤ ∫ z, f z.1 * f z.2 * Kbar β z.1 z.2 ∂(μ.prod μ) := by
  let F : HH × (XX × XX) → ℝ := fun p => f p.2.1 * f p.2.2 * K β p.1 p.2.1 p.2.2
  have hm : Measurable F := ((hf.comp (measurable_fst.comp measurable_snd)).mul
    (hf.comp (measurable_snd.comp measurable_snd))).mul (K_joint_measurable β)
  have hi : Integrable F (η.prod (μ.prod μ)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (C*C*Real.exp (|β| * stepBound d L N)) ?_
    refine ae_of_all _ fun p => ?_
    dsimp [F]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hfb _) (hfb _) (abs_nonneg _) hC)
      (K_bound _ _ _ _) (abs_nonneg _) (by positivity)
  have h := temporal_averaged_form_nonneg hb hf hC hfb hinv
  change 0 ≤ ∫ h, (∫ z, F (h,z) ∂(μ.prod μ)) ∂η at h
  rw [← integral_prod F hi, integral_prod_symm F hi] at h
  have he : (fun z : XX × XX => ∫ h : HH, F (h,z) ∂η) =
      fun z => f z.1 * f z.2 * Kbar β z.1 z.2 := by
    funext z
    dsimp [F,Kbar]
    exact integral_const_mul _ _
  rw [he] at h
  exact h

/-- Unnormalized finite physical transfer on the actual Haar configuration space. -/
noncomputable def transfer (β : ℝ) (f : XX → ℝ) (V : XX) : ℝ :=
  ∫ W, Kbar β V W * f W ∂μ

theorem transfer_measurable (β : ℝ) {f : XX → ℝ} (hf : Measurable f) :
    Measurable (transfer β f) := by
  exact ((Kbar_measurable β).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem transfer_bound (β : ℝ) {f : XX → ℝ} (hf : Integrable f μ) (V : XX) :
    |transfer β f V| ≤ Real.exp (|β| * stepBound d L N) * ∫ W, |f W| ∂μ := by
  unfold transfer
  calc
    |∫ W : XX, Kbar β V W * f W ∂μ| ≤ ∫ W : XX, |Kbar β V W * f W| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun W : XX => Kbar β V W * f W)
    _ ≤ ∫ W : XX, Real.exp (|β| * stepBound d L N) * |f W| ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hf.abs.const_mul _)
      refine ae_of_all _ fun W => ?_
      change |Kbar β V W * f W| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (Kbar_bound β V W) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem bounded_transfer_quadratic_nonneg {β : ℝ} (hb : 0 ≤ β)
    {f : XX → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ x, |f x| ≤ C) (hinv : ∀ g V, f (acaoP g V) = f V) :
    0 ≤ ∫ V, f V * transfer β f V ∂μ := by
  let F : XX × XX → ℝ := fun z => f z.1 * f z.2 * Kbar β z.1 z.2
  have hm : Measurable F := ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).mul (Kbar_measurable β)
  have hi : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (C*C*Real.exp (|β| * stepBound d L N)) ?_
    refine ae_of_all _ fun z => ?_
    dsimp [F]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hfb _) (hfb _) (abs_nonneg _) hC)
      (Kbar_bound _ _ _) (abs_nonneg _) (by positivity)
  have h := Kbar_form_nonneg hb hf hC hfb hinv
  change 0 ≤ ∫ z, F z ∂(μ.prod μ) at h
  rw [integral_prod F hi] at h
  have he : (fun V : XX => ∫ W : XX, F (V,W) ∂μ) =
      fun V => f V * transfer β f V := by
    funext V
    unfold transfer
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun W => by dsimp [F]; ring
  rw [he] at h
  exact h

#print axioms Kbar_measurable
#print axioms Kbar_bound
#print axioms Kbar_form_nonneg
#print axioms transfer_measurable
#print axioms transfer_bound
#print axioms bounded_transfer_quadratic_nonneg
end ATK.WilsonTransferPositive
