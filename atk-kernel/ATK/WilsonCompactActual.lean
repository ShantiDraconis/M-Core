import ATK.WilsonKernelContinuous
import ATK.WilsonIntegralCompact

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance actualCompactMS : MeasurableSpace (SU N) := borel _
local instance actualCompactBorel : BorelSpace (SU N) := ⟨rfl⟩
noncomputable local instance actualCompactMatrixMetric : MetricSpace (Matrix N N ℂ) :=
  inferInstanceAs (MetricSpace (N → N → ℂ))
local instance actualCompactSU : CompactSpace (SU N) := isCompact_iff_compactSpace.mp compact_su
local instance actualCompactMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

theorem CTlinear_compact (β : ℝ) : IsCompactOperator (CTlinear (d := d) (L := L) (N := N) β) :=
  generic_kernel_compact (Y := XX) (ν := μ)
    (Kbar_continuous (d := d) (L := L) (N := N) β)
    (fun z => Kbar_bound β z.1 z.2) (Real.exp_nonneg _) (CTlinear β)
    (fun f => CTlp_ae β f)

theorem Ctransfer_one_re (β : ℝ) (V : XX) :
    (Ctransfer β (fun _ => 1) V).re = transfer β (fun _ => 1) V := by
  unfold Ctransfer transfer
  simp only [mul_one]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem Ctransfer_one_lower (β : ℝ) (V : XX) :
    Real.exp (-(|β| * stepBound d L N)) ≤ (Ctransfer β (fun _ => 1) V).re := by
  rw [Ctransfer_one_re]
  exact transfer_one_lower β V

theorem CTlinear_ne_zero (β : ℝ) : (CTlinear (d := d) (L := L) (N := N) β) ≠ 0 := by
  intro hzero
  let f : CC := (memLp_const (μ := μ) (p := 2) (1 : ℂ)).toLp (fun _ => 1)
  have hf : f =ᵐ[μ] (fun _ => (1 : ℂ)) := (memLp_const (μ := μ) (p := 2) (1 : ℂ)).coeFn_toLp
  have h0 : CTlp β f = 0 := by
    change CTlinear β f = 0
    rw [hzero]
    rfl
  have hh := CTlp_ae β f
  rw [h0] at hh
  have hfalse : ∀ᵐ V : XX ∂(μ (d := d) (L := L) (N := N)), False := by
    filter_upwards [hh, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with V hV hZ
    have hv : Ctransfer (d := d) (L := L) (N := N) β (fun _ => 1) V = 0 := by
      rw [← Ctransfer_congr β hf V, ← hV, hZ]
      rfl
    have hp := Ctransfer_one_lower β V
    rw [hv, Complex.zero_re] at hp
    exact (not_le_of_gt (Real.exp_pos _)) hp
  have hm0 : μ (d := d) (L := L) (N := N) = 0 := by simpa using hfalse
  have h1 : μ (d := d) (L := L) (N := N) Set.univ = 1 := measure_univ
  rw [hm0] at h1
  simp at h1

#print axioms CTlinear_compact
#print axioms Ctransfer_one_re
#print axioms Ctransfer_one_lower
#print axioms CTlinear_ne_zero
end ATK.WilsonTransferPositive
