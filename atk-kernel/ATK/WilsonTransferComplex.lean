import ATK.WilsonTransferAllPositive

namespace ATK.WilsonTransferPositive
set_option maxHeartbeats 1200000
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal ComplexConjugate
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance complexTransferMS : MeasurableSpace (SU N) := borel _
local instance complexTransferMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

theorem C2_integrable (f : CC) : Integrable f μ :=
  (Lp.memLp f).integrable (by norm_num)

theorem C2_L1_bound (f : CC) : (∫ V, ‖f V‖ ∂μ) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

noncomputable def Ctransfer (β : ℝ) (f : XX → ℂ) (V : XX) : ℂ :=
  ∫ W, (Kbar β V W : ℂ) * f W ∂μ

theorem Ctransfer_measurable (β : ℝ) {f : XX → ℂ} (hf : Measurable f) :
    Measurable (Ctransfer β f) :=
  ((Complex.continuous_ofReal.measurable.comp (Kbar_measurable β)).mul
    (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem Ctransfer_bound (β : ℝ) {f : XX → ℂ} (hf : Integrable f μ) (V : XX) :
    ‖Ctransfer β f V‖ ≤ Real.exp (|β| * stepBound d L N) * ∫ W, ‖f W‖ ∂μ := by
  unfold Ctransfer
  calc
    _ ≤ ∫ W : XX, ‖(Kbar β V W : ℂ) * f W‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ W : XX, Real.exp (|β| * stepBound d L N) * ‖f W‖ ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.const_mul _)
      refine ae_of_all _ fun W => ?_
      change ‖(Kbar β V W : ℂ) * f W‖ ≤ Real.exp (|β| * stepBound d L N) * ‖f W‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Kbar_bound β V W) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

noncomputable def CTmem (β : ℝ) (f : CC) : MemLp (Ctransfer β f) 2 μ :=
  MemLp.of_bound (Ctransfer_measurable β (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    (Real.exp (|β| * stepBound d L N) * ‖f‖)
    (ae_of_all _ fun V => (Ctransfer_bound β (C2_integrable f) V).trans
      (mul_le_mul_of_nonneg_left (C2_L1_bound f) (Real.exp_nonneg _)))

noncomputable def CTlp (β : ℝ) (f : CC) : CC :=
  (CTmem β f).toLp (Ctransfer β f)

theorem CTlp_ae (β : ℝ) (f : CC) : CTlp β f =ᵐ[μ] Ctransfer β f :=
  (CTmem β f).coeFn_toLp

theorem CTlp_bound (β : ℝ) (f : CC) :
    ‖CTlp β f‖ ≤ Real.exp (|β| * stepBound d L N) * ‖f‖ := by
  have h : ∀ᵐ V ∂μ, ‖CTlp β f V‖ ≤ Real.exp (|β| * stepBound d L N) * ‖f‖ := by
    filter_upwards [CTlp_ae β f] with V h
    rw [h]
    exact (Ctransfer_bound β (C2_integrable f) V).trans
      (mul_le_mul_of_nonneg_left (C2_L1_bound f) (Real.exp_nonneg _))
  simpa [measureUnivNNReal, measure_univ] using Lp.norm_le_of_ae_bound (by positivity : 0 ≤ Real.exp (|β| * stepBound d L N) * ‖f‖) h

theorem generic_slice_Cintegrable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {k : Y × Y → ℝ} (hk : Measurable k) {B : ℝ} (hb : ∀ z, |k z| ≤ B)
    (V : Y) {f : Y → ℂ} (hf : Integrable f ν) :
    Integrable (fun W => (k (V,W) : ℂ) * f W) ν := by
  exact hf.bdd_mul ((Complex.continuous_ofReal.measurable.comp hk).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun W => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb (V,W))

theorem Ckernel_times_integrable (β : ℝ) (V : XX) {f : XX → ℂ} (hf : Integrable f μ) :
    Integrable (fun W => (Kbar β V W : ℂ) * f W) μ :=
  generic_slice_Cintegrable (Kbar_measurable (d := d) (L := L) (N := N) β)
    (fun z => Kbar_bound β z.1 z.2) V hf

theorem Ctransfer_congr (β : ℝ) {f g : XX → ℂ} (h : f =ᵐ[μ] g) (V : XX) :
    Ctransfer β f V = Ctransfer β g V := by
  apply integral_congr_ae
  filter_upwards [h] with W hW
  simp [hW]

theorem CTlp_add (β : ℝ) (f g : CC) : CTlp β (f+g) = CTlp β f + CTlp β g := by
  apply Lp.ext
  filter_upwards [CTlp_ae β (f+g), CTlp_ae β f,CTlp_ae β g,Lp.coeFn_add (CTlp β f) (CTlp β g)] with V h1 h2 h3 h4
  rw [h1,h4]
  change Ctransfer β (⇑(f+g)) V = CTlp β f V + CTlp β g V
  rw [h2,h3,Ctransfer_congr β (Lp.coeFn_add f g) V]
  unfold Ctransfer
  simp only [Pi.add_apply, mul_add]
  exact integral_add (Ckernel_times_integrable β V (C2_integrable f)) (Ckernel_times_integrable β V (C2_integrable g))

theorem CTlp_smul (β : ℝ) (c : ℂ) (f : CC) : CTlp β (c • f) = c • CTlp β f := by
  apply Lp.ext
  filter_upwards [CTlp_ae β (c • f), CTlp_ae β f,Lp.coeFn_smul c (CTlp β f)] with V h1 h2 h3
  rw [h1,h3]
  change Ctransfer β (⇑(c • f)) V = c * CTlp β f V
  rw [h2,Ctransfer_congr β (Lp.coeFn_smul c f) V]
  unfold Ctransfer
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by simp [smul_eq_mul]; ring

noncomputable def CTlinear (β : ℝ) : CC →L[ℂ] CC :=
  ({ toFun := CTlp β, map_add' := CTlp_add β, map_smul' := CTlp_smul β } : CC →ₗ[ℂ] CC).mkContinuous
    (Real.exp (|β| * stepBound d L N)) (CTlp_bound β)

#print axioms C2_integrable
#print axioms C2_L1_bound
#print axioms Ctransfer_measurable
#print axioms Ctransfer_bound
#print axioms CTmem
#print axioms CTlp_ae
#print axioms CTlp_bound
#print axioms generic_slice_Cintegrable
#print axioms Ckernel_times_integrable
#print axioms Ctransfer_congr
#print axioms CTlp_add
#print axioms CTlp_smul
#print axioms CTlinear
end ATK.WilsonTransferPositive
