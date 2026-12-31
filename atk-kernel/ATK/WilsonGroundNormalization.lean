import ATK.WilsonCompactActual
import ATK.WilsonGroundEigenvalue

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance groundNormMS : MeasurableSpace (SU N) := borel _
local instance groundNormMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

theorem CTlinear_top_eigenvector {β : ℝ} (hb : 0 ≤ β) :
    ∃ v : CC, v ≠ 0 ∧ CTlinear β v = (‖(CTlinear β : CC →L[ℂ] CC)‖ : ℂ) • v :=
  positive_compact_top_eigenvector (CTlinear β) (CTlinear_compact β)
    (fun f g => (CTlinear_symmetric β f g).symm)
    (CTlinear_nonneg hb) (CTlinear_ne_zero β)

noncomputable def vacuumEigenvalue (β : ℝ) : ℝ :=
  ‖(CTlinear (d := d) (L := L) (N := N) β : CC →L[ℂ] CC)‖

theorem vacuumEigenvalue_pos (β : ℝ) : 0 < vacuumEigenvalue (d := d) (L := L) (N := N) β :=
  norm_pos_iff.mpr (CTlinear_ne_zero β)

noncomputable def CTvacuum (β : ℝ) : CC →L[ℂ] CC :=
  ((vacuumEigenvalue (d := d) (L := L) (N := N) β)⁻¹ : ℂ) • CTlinear β

theorem CTvacuum_norm (β : ℝ) : ‖(CTvacuum β : CC →L[ℂ] CC)‖ = 1 := by
  unfold CTvacuum
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (vacuumEigenvalue_pos β)]
  unfold vacuumEigenvalue
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (CTlinear_ne_zero β))

theorem CTvacuum_contractive (β : ℝ) (v : CC) : ‖CTvacuum β v‖ ≤ ‖v‖ := by
  have h := (CTvacuum β : CC →L[ℂ] CC).le_opNorm v
  simpa only [CTvacuum_norm β, one_mul] using h

theorem CTvacuum_fixed {β : ℝ} (hb : 0 ≤ β) :
    ∃ v : CC, v ≠ 0 ∧ CTvacuum β v = v := by
  obtain ⟨v,hv,he⟩ := CTlinear_top_eigenvector (d := d) (L := L) (N := N) hb
  refine ⟨v,hv,?_⟩
  change ((vacuumEigenvalue (d := d) (L := L) (N := N) β)⁻¹ : ℂ) • CTlinear β v = v
  rw [he, smul_smul]
  unfold vacuumEigenvalue
  rw [inv_mul_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr (CTlinear_ne_zero (d := d) (L := L) (N := N) β)), one_smul]

#print axioms CTlinear_top_eigenvector
#print axioms vacuumEigenvalue_pos
#print axioms CTvacuum_norm
#print axioms CTvacuum_contractive
#print axioms CTvacuum_fixed
end ATK.WilsonTransferPositive
