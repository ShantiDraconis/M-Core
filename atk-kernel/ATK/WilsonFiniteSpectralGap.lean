import ATK.WilsonCompactActual
import ATK.WilsonGroundEigenvalue
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace ATK.WilsonTransferPositive
open Module End
open scoped ENNReal ComplexConjugate
set_option maxHeartbeats 1200000
section Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def groundSpace (T : E →L[ℂ] E) : Submodule ℂ E :=
  eigenspace T.toLinearMap (‖T‖ : ℂ)

noncomputable def excitedTransfer (T : E →L[ℂ] E) (hs : T.toLinearMap.IsSymmetric) :
    (groundSpace T)ᗮ →L[ℂ] (groundSpace T)ᗮ :=
  T.restrict (hs.invariant_orthogonalComplement_eigenspace (‖T‖ : ℂ))

theorem excitedTransfer_norm_le (T : E →L[ℂ] E) (hs : T.toLinearMap.IsSymmetric) :
    ‖excitedTransfer T hs‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact T.le_opNorm (v : E)

theorem excitedTransfer_norm_lt (T : E →L[ℂ] E) (hc : IsCompactOperator T)
    (hs : T.toLinearMap.IsSymmetric) (hp : ∀ v, 0 ≤ (inner ℂ v (T v)).re)
    (hne : T ≠ 0) : ‖excitedTransfer T hs‖ < ‖T‖ := by
  let S := excitedTransfer T hs
  have hle := excitedTransfer_norm_le T hs
  by_contra! hh
  have heq : ‖S‖ = ‖T‖ := le_antisymm hle hh
  have hsne : S ≠ 0 := by
    intro hz
    have hzero : ‖T‖ = 0 := heq.symm.trans (congrArg norm hz |>.trans (ContinuousLinearMap.opNorm_zero : ‖(0 : (groundSpace T)ᗮ →L[ℂ] (groundSpace T)ᗮ)‖ = 0))
    exact hne (norm_eq_zero.mp hzero)
  have hSc : IsCompactOperator S := hc.restrict' (hs.invariant_orthogonalComplement_eigenspace (‖T‖ : ℂ))
  have hSs : S.toLinearMap.IsSymmetric := hs.restrict_invariant
    (hs.invariant_orthogonalComplement_eigenspace (‖T‖ : ℂ))
  have hSp (v : (groundSpace T)ᗮ) : 0 ≤ (inner ℂ v (S v)).re := hp (v : E)
  obtain ⟨v,hvne,hv⟩ := positive_compact_top_eigenvector S hSc hSs hSp hsne
  have hv' : T (v : E) = (‖T‖ : ℂ) • (v : E) := by
    rw [heq] at hv
    exact congrArg Subtype.val hv
  have hvg : (v : E) ∈ groundSpace T := mem_eigenspace_iff.mpr hv'
  have hvo := (groundSpace T).inner_right_of_mem_orthogonal hvg v.property
  have hz : (v : E) = 0 := inner_self_eq_zero.mp hvo
  exact hvne (Subtype.ext hz)

theorem excited_ratio_lt_one (T : E →L[ℂ] E) (hc : IsCompactOperator T)
    (hs : T.toLinearMap.IsSymmetric) (hp : ∀ v, 0 ≤ (inner ℂ v (T v)).re)
    (hne : T ≠ 0) : ‖excitedTransfer T hs‖ / ‖T‖ < 1 := by
  rw [div_lt_iff₀ (norm_pos_iff.mpr hne), one_mul]
  exact excitedTransfer_norm_lt T hc hs hp hne

end Generic

open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance gapMS : MeasurableSpace (SU N) := borel _
local instance gapMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

theorem CTlinear_isSymmetric (β : ℝ) :
    (CTlinear β : CC →L[ℂ] CC).toLinearMap.IsSymmetric :=
  fun f g => (CTlinear_symmetric β f g).symm

theorem finite_wilson_gap {β : ℝ} (hb : 0 ≤ β) :
    ‖excitedTransfer (CTlinear β : CC →L[ℂ] CC) (CTlinear_isSymmetric β)‖ /
        ‖(CTlinear β : CC →L[ℂ] CC)‖ < 1 :=
  excited_ratio_lt_one (CTlinear β) (CTlinear_compact β) (CTlinear_isSymmetric β)
    (CTlinear_nonneg hb) (CTlinear_ne_zero β)

#print axioms excitedTransfer_norm_le
#print axioms excitedTransfer_norm_lt
#print axioms excited_ratio_lt_one
#print axioms CTlinear_isSymmetric
#print axioms finite_wilson_gap
end ATK.WilsonTransferPositive
