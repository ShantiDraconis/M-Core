import ATK.WilsonTransferL1
import Mathlib.MeasureTheory.Function.L2Space

namespace ATK.WilsonTransferPositive
set_option maxHeartbeats 1200000
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "LL" => Lp ℝ 2 (μ (d := d) (L := L) (N := N))

theorem L2_integrable (f : LL) : Integrable f μ :=
  (Lp.memLp f).integrable (by norm_num)

theorem L2_L1_bound (f : LL) : (∫ V, |f V| ∂μ) ≤ ‖f‖ := by
  rw [← show (∫ V, ‖f V‖ ∂μ) = ∫ V, |f V| ∂μ by rfl,
    integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

noncomputable def Tmem (β : ℝ) (f : LL) : MemLp (transfer β f) 2 μ :=
  MemLp.of_bound (transfer_measurable β (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    (Real.exp (|β| * stepBound d L N) * ‖f‖)
    (ae_of_all _ fun V => (transfer_bound β (L2_integrable f) V).trans
      (mul_le_mul_of_nonneg_left (L2_L1_bound f) (Real.exp_nonneg _)))

noncomputable def Tlp (β : ℝ) (f : LL) : LL :=
  (Tmem β f).toLp (transfer β f)

theorem Tlp_ae (β : ℝ) (f : LL) : Tlp β f =ᵐ[μ] transfer β f :=
  (Tmem β f).coeFn_toLp

theorem Tlp_bound (β : ℝ) (f : LL) :
    ‖Tlp β f‖ ≤ Real.exp (|β| * stepBound d L N) * ‖f‖ := by
  have h : ∀ᵐ V ∂μ, ‖Tlp β f V‖ ≤ Real.exp (|β| * stepBound d L N) * ‖f‖ := by
    filter_upwards [Tlp_ae β f] with V h
    rw [h]
    exact (transfer_bound β (L2_integrable f) V).trans
      (mul_le_mul_of_nonneg_left (L2_L1_bound f) (Real.exp_nonneg _))
  simpa [measureUnivNNReal, measure_univ] using Lp.norm_le_of_ae_bound (by positivity : 0 ≤ Real.exp (|β| * stepBound d L N) * ‖f‖) h

theorem generic_slice_integrable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {k : Y × Y → ℝ} (hk : Measurable k) {B : ℝ} (hb : ∀ z, |k z| ≤ B)
    (V : Y) {f : Y → ℝ} (hf : Integrable f ν) :
    Integrable (fun W => k (V,W) * f W) ν := by
  exact hf.bdd_mul (hk.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun W => hb (V,W))

theorem kernel_times_integrable (β : ℝ) (V : XX) {f : XX → ℝ} (hf : Integrable f μ) :
    Integrable (fun W => Kbar β V W * f W) μ :=
  generic_slice_integrable (Kbar_measurable (d := d) (L := L) (N := N) β)
    (fun z => Kbar_bound β z.1 z.2) V hf

theorem transfer_congr (β : ℝ) {f g : XX → ℝ} (h : f =ᵐ[μ] g) (V : XX) :
    transfer β f V = transfer β g V := by
  apply integral_congr_ae
  filter_upwards [h] with W hW
  simp [hW]

theorem Tlp_add (β : ℝ) (f g : LL) : Tlp β (f+g) = Tlp β f + Tlp β g := by
  apply Lp.ext
  filter_upwards [Tlp_ae β (f+g), Tlp_ae β f,Tlp_ae β g,Lp.coeFn_add (Tlp β f) (Tlp β g)] with V h1 h2 h3 h4
  rw [h1,h4]
  change transfer β (⇑(f+g)) V = Tlp β f V + Tlp β g V
  rw [h2,h3,transfer_congr β (Lp.coeFn_add f g) V]
  unfold transfer
  simp only [Pi.add_apply, mul_add]
  exact integral_add (kernel_times_integrable β V (L2_integrable f)) (kernel_times_integrable β V (L2_integrable g))

theorem Tlp_smul (β c : ℝ) (f : LL) : Tlp β (c • f) = c • Tlp β f := by
  apply Lp.ext
  filter_upwards [Tlp_ae β (c • f), Tlp_ae β f,Lp.coeFn_smul c (Tlp β f)] with V h1 h2 h3
  rw [h1,h3]
  change transfer β (⇑(c • f)) V = c * Tlp β f V
  rw [h2,transfer_congr β (Lp.coeFn_smul c f) V]
  unfold transfer
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by simp [smul_eq_mul]; ring

noncomputable def Tlinear (β : ℝ) : LL →L[ℝ] LL :=
  ({ toFun := Tlp β, map_add' := Tlp_add β, map_smul' := Tlp_smul β } : LL →ₗ[ℝ] LL).mkContinuous
    (Real.exp (|β| * stepBound d L N)) (Tlp_bound β)

#print axioms L2_integrable
#print axioms L2_L1_bound
#print axioms Tmem
#print axioms Tlp_ae
#print axioms Tlp_bound
#print axioms generic_slice_integrable
#print axioms kernel_times_integrable
#print axioms transfer_congr
#print axioms Tlp_add
#print axioms Tlp_smul
#print axioms Tlinear
end ATK.WilsonTransferPositive
