import ATK.BoundedWilsonLaw
import ATK.UnitaryWilsonProducer
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal
namespace ATK.SpecialUnitaryWilsonProducer
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida
variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev SU (N : Type*) [Fintype N] [DecidableEq N] := Matrix.specialUnitaryGroup N ℂ

noncomputable local instance suMeasurable : MeasurableSpace (SU N) := borel _
local instance suBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance suInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountable : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountable : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance suT2 : T2Space (SU N) := Topology.IsEmbedding.subtypeVal.t2Space
local instance suTopGroup : IsTopologicalGroup (SU N) where

theorem compact_su : IsCompact (SU N : Set (Matrix N N ℂ)) := by
  have hc : IsClosed {A : Matrix N N ℂ | A.det = 1} :=
    isClosed_singleton.preimage (continuous_id.matrix_det)
  have heq : (SU N : Set (Matrix N N ℂ)) =
      (Matrix.unitaryGroup N ℂ : Set (Matrix N N ℂ)) ∩ {A | A.det = 1} := rfl
  rw [heq]
  exact ATK.UnitaryWilsonProducer.compact_unitary.inter_right hc

local instance suCompact : CompactSpace (SU N) := isCompact_iff_compactSpace.mp compact_su

def toUnitary (A : SU N) : Matrix.unitaryGroup N ℂ := ⟨A.val, A.prop.1⟩

noncomputable def suTrace (A : SU N) : ℝ := reTr (toUnitary A)

theorem suTrace_class : Classe (suTrace (N := N)) := by
  intro g h
  change reTr (toUnitary (g * h * g⁻¹)) = reTr (toUnitary h)
  have e : toUnitary (g * h * g⁻¹) = toUnitary g * toUnitary h * (toUnitary g)⁻¹ := rfl
  rw [e, reTr_classe]

theorem suTrace_measurable : Measurable (suTrace (N := N)) := by
  have h : Continuous (suTrace (N := N)) :=
    Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)
  exact h.measurable

theorem suTrace_abs (A : SU N) : |suTrace A| ≤ (Fintype.card N : ℝ) :=
  ATK.UnitaryWilsonProducer.abs_reTr_le (toUnitary A)

noncomputable def suHaarCompact : PositiveCompacts (SU N) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
noncomputable def suHaar : Measure (SU N) := haarMeasure suHaarCompact

theorem suHaar_probability : IsProbabilityMeasure (suHaar (N := N)) :=
  ⟨haarMeasure_self (K₀ := suHaarCompact)⟩
theorem suHaar_left : (suHaar (N := N)).IsMulLeftInvariant := by
  unfold suHaar
  infer_instance
theorem suHaar_right : (suHaar (N := N)).IsMulRightInvariant := by
  letI := suHaar_probability (N := N)
  letI := suHaar_left (N := N)
  constructor
  intro g
  let ν := Measure.map (· * g) (suHaar (N := N))
  have hν : ν Set.univ = 1 := by
    dsimp [ν]
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  letI : ν.IsMulLeftInvariant := by dsimp [ν]; infer_instance
  exact ((haarMeasure_eq_iff (suHaarCompact (N := N)) ν).mpr hν).symm

variable {d L : ℕ} [NeZero L]
noncomputable def suWilson (d L : ℕ) [NeZero L] (β : ℝ) : Measure (ElosP d L (SU N)) :=
  ATK.BoundedWilsonLaw.normalizedWilson suTrace suHaar d L β

theorem su_partition_bounds (β : ℝ) :
    ENNReal.ofReal (Real.exp (-|β| * ATK.BoundedWilsonLaw.actionBound d L (Fintype.card N))) ≤
      ATK.BoundedWilsonLaw.partition (suTrace (N := N)) suHaar d L β ∧
    ATK.BoundedWilsonLaw.partition (suTrace (N := N)) suHaar d L β ≤
      ENNReal.ofReal (Real.exp (|β| * ATK.BoundedWilsonLaw.actionBound d L (Fintype.card N))) := by
  letI := suHaar_probability (N := N)
  exact ATK.BoundedWilsonLaw.partition_bounds suTrace _ suTrace_abs suHaar β

theorem actual_su_probability (β : ℝ) : IsProbabilityMeasure (suWilson (N := N) d L β) := by
  letI := suHaar_probability (N := N)
  exact ATK.BoundedWilsonLaw.normalizedWilson_probability suTrace _ suTrace_abs suHaar β

theorem actual_su_gauge_invariance (β : ℝ) {O : ElosP d L (SU N) → ℝ≥0∞}
    (hO : Measurable O) (g : Calibre d L (SU N)) :
    ∫⁻ V, O (acaoP g V) ∂(suWilson d L β) =
    ∫⁻ V, O V ∂(suWilson d L β) := by
  letI := suHaar_probability (N := N)
  letI := suHaar_left (N := N)
  letI := suHaar_right (N := N)
  exact ATK.BoundedWilsonLaw.normalized_gauge_invariance suTrace suTrace_measurable
    suTrace_class suHaar β hO g


theorem actual_su_measurePreserving (β : ℝ) (g : Calibre d L (SU N)) :
    MeasurePreserving (acaoP g) (suWilson d L β) (suWilson d L β) := by
  letI := suHaar_probability (N := N)
  letI := suHaar_left (N := N)
  letI := suHaar_right (N := N)
  exact ATK.BoundedWilsonLaw.normalized_gauge_measurePreserving suTrace suTrace_measurable
    suTrace_class suHaar β g

#print axioms compact_su
#print axioms suTrace_class
#print axioms suTrace_measurable
#print axioms suTrace_abs
#print axioms suHaar_probability
#print axioms suHaar_left
#print axioms suHaar_right
#print axioms su_partition_bounds
#print axioms actual_su_probability
#print axioms actual_su_gauge_invariance
#print axioms actual_su_measurePreserving
end ATK.SpecialUnitaryWilsonProducer
