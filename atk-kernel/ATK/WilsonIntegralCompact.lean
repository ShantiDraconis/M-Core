import ATK.WilsonTransferStrictPositive
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace ATK.WilsonTransferPositive
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
set_option maxHeartbeats 1200000

section Generic
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {ν : Measure Y} [IsProbabilityMeasure ν]

noncomputable def integralKernel (k : Y × Y → ℝ) (f : Y → ℂ) (V : Y) : ℂ :=
  ∫ W, (k (V,W) : ℂ) * f W ∂ν

theorem kernel_oscillation {k : Y × Y → ℝ} (hk : Continuous k)
    {B : ℝ} (hB : ∀ z, |k z| ≤ B) {f : Y → ℂ} (hf : Integrable f ν)
    (V V' : Y) {ε : ℝ} (hδ : ∀ W, |k (V,W) - k (V',W)| ≤ ε) :
    dist (integralKernel (ν := ν) k f V) (integralKernel (ν := ν) k f V') ≤
      ε * ∫ W, ‖f W‖ ∂ν := by
  unfold integralKernel
  rw [dist_eq_norm, ← integral_sub (generic_slice_Cintegrable hk.measurable hB V hf)
    (generic_slice_Cintegrable hk.measurable hB V' hf)]
  calc
    _ ≤ ∫ W, ‖(k (V,W) : ℂ) * f W - (k (V',W) : ℂ) * f W‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ W, ε * ‖f W‖ ∂ν := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.const_mul _)
      refine ae_of_all _ fun W => ?_
      change ‖(k (V,W) : ℂ) * f W - (k (V',W) : ℂ) * f W‖ ≤ ε * ‖f W‖
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hδ W) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem kernel_uniform_modulus {k : Y × Y → ℝ} (hk : Continuous k) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ V V' : Y, dist V V' < δ → ∀ W, |k (V,W) - k (V',W)| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hk) ε he
  refine ⟨δ,hδ,?_⟩
  intro V V' hv W
  have hh := h (a := (V,W)) (b := (V',W)) (by simpa only [dist_prod_same_right] using hv)
  exact le_of_lt (by simpa only [Real.dist_eq] using hh)

theorem kernel_integral_continuous {k : Y × Y → ℝ} (hk : Continuous k)
    {B : ℝ} (hB : ∀ z, |k z| ≤ B) {f : Y → ℂ} (hf : Integrable f ν) :
    Continuous (integralKernel (ν := ν) k f) := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε he
  let M := ∫ W, ‖f W‖ ∂ν
  have hM : 0 ≤ M := integral_nonneg (fun W => norm_nonneg _)
  have hp : 0 < M + 1 := by linarith
  obtain ⟨δ,hδ,h⟩ := kernel_uniform_modulus hk (div_pos he hp)
  refine ⟨δ,hδ,?_⟩
  intro V V' hv
  have hh := kernel_oscillation hk hB hf V V' (h V V' hv)
  apply hh.trans_lt
  change ε / (M+1) * M < ε
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  nlinarith

theorem kernel_integral_bound {k : Y × Y → ℝ} (hk : Continuous k)
    {B : ℝ} (hB : ∀ z, |k z| ≤ B) {f : Y → ℂ} (hf : Integrable f ν) (V : Y) :
    ‖integralKernel (ν := ν) k f V‖ ≤ B * ∫ W, ‖f W‖ ∂ν := by
  unfold integralKernel
  calc
    _ ≤ ∫ W, ‖(k (V,W) : ℂ) * f W‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ W, B * ‖f W‖ ∂ν := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.const_mul _)
      refine ae_of_all _ fun W => ?_
      change ‖(k (V,W) : ℂ) * f W‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB (V,W)) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem generic_C2_L1 (f : Lp ℂ 2 ν) : (∫ V, ‖f V‖ ∂ν) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

noncomputable def kernelBCF {k : Y × Y → ℝ} (hk : Continuous k)
    {B : ℝ} (hB : ∀ z, |k z| ≤ B) (f : Lp ℂ 2 ν) : BoundedContinuousFunction Y ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨integralKernel (ν := ν) k f, kernel_integral_continuous hk hB
      ((Lp.memLp f).integrable (by norm_num))⟩

theorem kernelBCF_compact_image {k : Y × Y → ℝ} (hk : Continuous k)
    {B : ℝ} (hB : ∀ z, |k z| ≤ B) (hB0 : 0 ≤ B) :
    IsCompact (closure (kernelBCF hk hB '' closedBall (0 : Lp ℂ 2 ν) 1)) := by
  let A := kernelBCF hk hB '' closedBall (0 : Lp ℂ 2 ν) 1
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) B) (isCompact_closedBall _ _)
  · intro g x hg
    rcases hg with ⟨f,hf,rfl⟩
    rw [mem_closedBall, dist_zero_right] at hf ⊢
    change ‖integralKernel (ν := ν) k f x‖ ≤ B
    exact (kernel_integral_bound hk hB ((Lp.memLp f).integrable (by norm_num)) x).trans
      (by simpa using mul_le_mul_of_nonneg_left ((generic_C2_L1 f).trans hf) hB0)
  · apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := kernel_uniform_modulus hk (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro x y hxy g
    rcases g with ⟨g,hg⟩
    rcases hg with ⟨f,hf,rfl⟩
    rw [mem_closedBall, dist_zero_right] at hf
    change dist (integralKernel (ν := ν) k f x) (integralKernel (ν := ν) k f y) < ε
    apply (kernel_oscillation hk hB ((Lp.memLp f).integrable (by norm_num)) x y (h x y hxy)).trans_lt
    have hle := mul_le_mul_of_nonneg_left ((generic_C2_L1 f).trans hf) (le_of_lt (half_pos hε))
    nlinarith

theorem generic_kernel_compact {k : Y × Y → ℝ} (hk : Continuous k)
    {B : ℝ} (hB : ∀ z, |k z| ≤ B) (hB0 : 0 ≤ B)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ f, T f =ᵐ[ν] integralKernel (ν := ν) k f) :
    IsCompactOperator T := by
  let A := kernelBCF hk hB '' closedBall (0 : Lp ℂ 2 ν) 1
  let J := BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ
  apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨J '' closure A, (kernelBCF_compact_image hk hB hB0).image J.continuous, ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨kernelBCF hk hB f, subset_closure ⟨f,hf,rfl⟩, ?_⟩
  apply Lp.ext
  have hJ := BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 ν ℂ (kernelBCF hk hB f)
  exact hJ.trans (hT f).symm

#print axioms kernel_oscillation
#print axioms kernel_uniform_modulus
#print axioms kernel_integral_continuous
#print axioms kernel_integral_bound
#print axioms generic_C2_L1
#print axioms kernelBCF_compact_image
#print axioms generic_kernel_compact
end Generic

end ATK.WilsonTransferPositive
