import ATK.WilsonTransferComplexForm

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance strictTransferMS : MeasurableSpace (SU N) := borel _
local instance strictMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local instance strictEta : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "HH" => H (d := d) (L := L) (N := N)

theorem K_lower (β : ℝ) (h : HH) (V W : XX) :
    Real.exp (-(|β| * stepBound d L N)) ≤ K β h V W := by
  unfold K
  apply Real.exp_le_exp.mpr
  have h0 : |-β * stepAction suTrace (curry V) (curry W) h| ≤ |β| * stepBound d L N := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (step_bound V W h) (abs_nonneg _)
  exact (neg_le_neg h0).trans (neg_abs_le _)

theorem measurable_first_section {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A × B → ℝ} (hf : Measurable f) (b : B) :
    Measurable (fun a => f (a,b)) := hf.comp (measurable_id.prodMk measurable_const)

theorem Kbar_lower (β : ℝ) (V W : XX) :
    Real.exp (-(|β| * stepBound d L N)) ≤ Kbar β V W := by
  unfold Kbar
  have hm : Measurable (fun h : HH => K β h V W) :=
    measurable_first_section (K_joint_measurable (d := d) (L := L) (N := N) β) (V,W)
  have hi : Integrable (fun h : HH => K β h V W) η :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun h => K_bound β h V W)
  simpa using integral_mono (integrable_const (μ := η) (Real.exp (-(|β| * stepBound d L N)))) hi
    (fun h => K_lower β h V W)

theorem Kbar_strictly_positive (β : ℝ) (V W : XX) : 0 < Kbar β V W :=
  (Real.exp_pos _).trans_le (Kbar_lower β V W)

theorem transfer_one_lower (β : ℝ) (V : XX) :
    Real.exp (-(|β| * stepBound d L N)) ≤ transfer β (fun _ => 1) V := by
  unfold transfer
  simp only [mul_one]
  have hm : Measurable (fun W : XX => Kbar β V W) :=
    measurable_section (Kbar_measurable (d := d) (L := L) (N := N) β) V
  have hi : Integrable (fun W : XX => Kbar β V W) μ :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun W => Kbar_bound β V W)
  simpa using integral_mono (integrable_const (μ := μ) (Real.exp (-(|β| * stepBound d L N)))) hi
    (fun W => Kbar_lower β V W)

#print axioms K_lower
#print axioms Kbar_lower
#print axioms Kbar_strictly_positive
#print axioms transfer_one_lower
end ATK.WilsonTransferPositive
