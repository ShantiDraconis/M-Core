import ATK.WilsonFiniteSpectralGap
import ATK.WilsonGroundNormalization

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance finiteDecayMS : MeasurableSpace (SU N) := borel _
local instance finiteDecayMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

noncomputable def genericExcitedNormalized {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (hs : T.toLinearMap.IsSymmetric) :
    (groundSpace T)ᗮ →L[ℂ] (groundSpace T)ᗮ :=
  (‖T‖ : ℂ)⁻¹ • excitedTransfer T hs

theorem genericExcitedNormalized_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (hs : T.toLinearMap.IsSymmetric) :
    ‖genericExcitedNormalized T hs‖ ≤ ‖excitedTransfer T hs‖ / ‖T‖ := by
  unfold genericExcitedNormalized
  calc
    _ ≤ ‖(‖T‖ : ℂ)⁻¹‖ * ‖excitedTransfer T hs‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ = _ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; ring


noncomputable def excitedNormalized (β : ℝ) :
    (groundSpace (CTlinear β : CC →L[ℂ] CC))ᗮ →L[ℂ] (groundSpace (CTlinear β : CC →L[ℂ] CC))ᗮ :=
  genericExcitedNormalized (CTlinear β) (CTlinear_isSymmetric β)

theorem excitedNormalized_norm (β : ℝ) :
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖ ≤
      ‖excitedTransfer (CTlinear β : CC →L[ℂ] CC) (CTlinear_isSymmetric β)‖ /
        ‖(CTlinear β : CC →L[ℂ] CC)‖ := by
  exact genericExcitedNormalized_norm _ _

theorem excitedNormalized_norm_lt_one {β : ℝ} (hb : 0 ≤ β) :
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖ < 1 := by
  exact (excitedNormalized_norm (d := d) (L := L) (N := N) β).trans_lt (finite_wilson_gap hb)

/-- Finite-cutoff time decay on the complement of the complete top eigenspace.
    The rate may depend on cutoff, volume and coupling. -/
theorem finite_wilson_decay {β a : ℝ} (hb : 0 ≤ β) (ha : 0 < a) :
    ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ,
      ‖(excitedNormalized (d := d) (L := L) (N := N) β)^n‖ ≤
        Real.exp (-a*m*n) := by
  let S := excitedNormalized (d := d) (L := L) (N := N) β
  let q := (1 + ‖S‖)/2
  have hS : ‖S‖ < 1 := excitedNormalized_norm_lt_one hb
  have hq0 : 0 < q := by dsimp [q]; linarith [norm_nonneg S]
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hSq : ‖S‖ ≤ q := by dsimp [q]; linarith
  let m := -Real.log q / a
  have hm : 0 < m := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) ha
  refine ⟨m,hm,?_⟩
  intro n
  change ‖S^n‖ ≤ Real.exp (-a*m*n)
  have harg : -a*m*(n:ℝ) = Real.log q*n := by
    dsimp [m]
    field_simp
  rw [harg, mul_comm, Real.exp_nat_mul, Real.exp_log hq0]
  cases n with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n =>
    exact (norm_pow_le' S (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg S) hSq _)

#print axioms excitedNormalized_norm
#print axioms excitedNormalized_norm_lt_one
#print axioms finite_wilson_decay
end ATK.WilsonTransferPositive
