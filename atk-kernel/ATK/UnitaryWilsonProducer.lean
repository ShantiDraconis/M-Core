import ATK.WilsonMeasurableProducer
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal
namespace ATK.UnitaryWilsonProducer
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.WilsonMeasurableProducer
variable {N : Type*} [Fintype N] [DecidableEq N]

-- The measurable structure is the Borel structure of the actual unitary subtype.
noncomputable local instance unitaryMeasurable : MeasurableSpace (Matrix.unitaryGroup N ℂ) :=
  borel _
local instance unitaryBorel : BorelSpace (Matrix.unitaryGroup N ℂ) := ⟨rfl⟩
local instance unitaryInv : ContinuousInv (Matrix.unitaryGroup N ℂ) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountable : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance unitarySecondCountable : SecondCountableTopology (Matrix.unitaryGroup N ℂ) := by
  change SecondCountableTopology {A : Matrix N N ℂ // A ∈ Matrix.unitaryGroup N ℂ}
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem continuous_reTr : Continuous (reTr (N := N)) :=
  Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)
theorem measurable_reTr : Measurable (reTr (N := N)) := continuous_reTr.measurable

theorem abs_reTr_le (U : Matrix.unitaryGroup N ℂ) : |reTr U| ≤ (Fintype.card N : ℝ) := by
  unfold reTr Matrix.trace
  rw [Complex.re_sum]
  calc
    |∑ i, (U.val i i).re| ≤ ∑ i, |(U.val i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : N, (1 : ℝ) := Finset.sum_le_sum (fun i _ =>
      (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary U.prop i i))
    _ = _ := by simp

theorem measurable_unitary_weight {d L : ℕ} [NeZero L] (β : ℝ) :
    Measurable (pesoWilson (d := d) (L := L) (reTr (N := N)) β) :=
  measurable_pesoWilson measurable_reTr β


variable {d L : ℕ} [NeZero L]

/-- Exact uniform bound on the finite-lattice Wilson action. -/
def actionBound (d L n : ℕ) : ℝ := (L : ℝ)^d * (d : ℝ)^2 * (1 + n)

theorem abs_wilson_le (V : ElosP d L (Matrix.unitaryGroup N ℂ)) :
    |wilson reTr (curry V)| ≤ actionBound d L (Fintype.card N) := by
  classical
  unfold wilson
  calc
    |∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
      (1 - reTr (plaqueta (curry V) x i j))| ≤
       ∑ x : Sitio d L, |∑ i : Fin d, ∑ j : Fin d,
      (1 - reTr (plaqueta (curry V) x i j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Sitio d L, ∑ i : Fin d, |∑ j : Fin d,
      (1 - reTr (plaqueta (curry V) x i j))| :=
       Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
      |1 - reTr (plaqueta (curry V) x i j)| :=
       Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun i _ =>
         Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _ : Sitio d L, ∑ _ : Fin d, ∑ _ : Fin d, (1 + (Fintype.card N : ℝ)) := by
      refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => ?_)))
      exact (abs_sub _ _).trans (by rw [abs_one]; gcongr; exact abs_reTr_le _)
    _ = _ := by simp [actionBound, Sitio, Fintype.card_fun, pow_two, mul_assoc]; ring

theorem weight_bounds (β : ℝ) (V : ElosP d L (Matrix.unitaryGroup N ℂ)) :
    ENNReal.ofReal (Real.exp (-|β| * actionBound d L (Fintype.card N))) ≤
      pesoWilson reTr β V ∧
    pesoWilson reTr β V ≤
      ENNReal.ofReal (Real.exp (|β| * actionBound d L (Fintype.card N))) := by
  have h := abs_wilson_le V
  have hh : |(-β) * wilson reTr (curry V)| ≤ |β| * actionBound d L (Fintype.card N) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [abs_le] at hh
  unfold pesoWilson
  constructor
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith [hh.1]
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh.2)

theorem partition_bounds (μ : Measure (Matrix.unitaryGroup N ℂ)) [IsProbabilityMeasure μ]
    (β : ℝ) :
    ENNReal.ofReal (Real.exp (-|β| * actionBound d L (Fintype.card N))) ≤
      (∫⁻ V : ElosP d L (Matrix.unitaryGroup N ℂ), pesoWilson reTr β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) ∧
    (∫⁻ V : ElosP d L (Matrix.unitaryGroup N ℂ), pesoWilson reTr β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) ≤
      ENNReal.ofReal (Real.exp (|β| * actionBound d L (Fintype.card N))) := by
  let π : Measure (ElosP d L (Matrix.unitaryGroup N ℂ)) := Measure.pi fun _ => μ
  have hπ : π Set.univ = 1 := by simp [π, Measure.pi_univ]
  constructor
  · calc
     _ = ∫⁻ _ : ElosP d L (Matrix.unitaryGroup N ℂ),
       ENNReal.ofReal (Real.exp (-|β| * actionBound d L (Fintype.card N))) ∂π := by
        rw [lintegral_const, hπ, mul_one]
     _ ≤ _ := lintegral_mono (fun V => (weight_bounds β V).1)
  · calc
     _ ≤ ∫⁻ _ : ElosP d L (Matrix.unitaryGroup N ℂ),
       ENNReal.ofReal (Real.exp (|β| * actionBound d L (Fintype.card N))) ∂π :=
        lintegral_mono (fun V => (weight_bounds β V).2)
     _ = _ := by rw [lintegral_const, hπ, mul_one]

theorem partition_pos_finite (μ : Measure (Matrix.unitaryGroup N ℂ)) [IsProbabilityMeasure μ]
    (β : ℝ) :
    0 < (∫⁻ V : ElosP d L (Matrix.unitaryGroup N ℂ), pesoWilson reTr β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) ∧
    (∫⁻ V : ElosP d L (Matrix.unitaryGroup N ℂ), pesoWilson reTr β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) < ⊤ := by
  have h := partition_bounds (d := d) (L := L) μ β
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h.1,
    lt_of_le_of_lt h.2 ENNReal.ofReal_lt_top⟩

theorem unitary_consumer (μ : Measure (Matrix.unitaryGroup N ℂ)) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ)
    {O : ElosP d L (Matrix.unitaryGroup N ℂ) → ℝ≥0∞}
    (hO : Measurable O) (g : Calibre d L (Matrix.unitaryGroup N ℂ)) :
    ∫⁻ V, O (acaoP g V) * pesoWilson reTr β V ∂(Measure.pi fun _ : Sitio d L × Fin d => μ) =
      ∫⁻ V, O V * pesoWilson reTr β V ∂(Measure.pi fun _ : Sitio d L × Fin d => μ) :=
  original_consumer μ measurable_reTr reTr_classe β hO g


noncomputable def partition (μ : Measure (Matrix.unitaryGroup N ℂ)) (d L : ℕ) [NeZero L]
    (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ V : ElosP d L (Matrix.unitaryGroup N ℂ), pesoWilson reTr β V
    ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)

/-- The exact normalization of a finite-lattice Wilson law. -/
noncomputable def normalizedWilson (μ : Measure (Matrix.unitaryGroup N ℂ)) (d L : ℕ) [NeZero L]
    (β : ℝ) : Measure (ElosP d L (Matrix.unitaryGroup N ℂ)) :=
  (partition μ d L β)⁻¹ • (Measure.pi fun _ : Sitio d L × Fin d => μ).withDensity
    (pesoWilson reTr β)

theorem normalizedWilson_probability (μ : Measure (Matrix.unitaryGroup N ℂ))
    [IsProbabilityMeasure μ] (β : ℝ) :
    IsProbabilityMeasure (normalizedWilson μ d L β) := by
  constructor
  unfold normalizedWilson
  rw [Measure.smul_apply, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  change (partition μ d L β)⁻¹ * partition μ d L β = 1
  have h := partition_pos_finite (d := d) (L := L) μ β
  exact ENNReal.inv_mul_cancel (ne_of_gt h.1) (ne_of_lt h.2)

theorem normalized_gauge_invariance (μ : Measure (Matrix.unitaryGroup N ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ)
    {O : ElosP d L (Matrix.unitaryGroup N ℂ) → ℝ≥0∞}
    (hO : Measurable O) (g : Calibre d L (Matrix.unitaryGroup N ℂ)) :
    ∫⁻ V, O (acaoP g V) ∂(normalizedWilson μ d L β) =
    ∫⁻ V, O V ∂(normalizedWilson μ d L β) := by
  have hOg : Measurable (fun V => O (acaoP g V)) :=
    hO.comp (acao_preserva μ g).measurable
  unfold normalizedWilson
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_unitary_weight β) hOg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_unitary_weight β) hO]
  simp only [Pi.mul_apply, mul_comm (pesoWilson reTr β _)]
  exact congrArg (fun a => (partition μ d L β)⁻¹ • a) (unitary_consumer μ β hO g)


-- Compactness and Haar existence use the genuine unitary group, not a toy carrier.
local instance unitaryT2 : T2Space (Matrix.unitaryGroup N ℂ) :=
  Topology.IsEmbedding.subtypeVal.t2Space
local instance unitaryTopGroup : IsTopologicalGroup (Matrix.unitaryGroup N ℂ) where

theorem compact_unitary : IsCompact (Matrix.unitaryGroup N ℂ : Set (Matrix N N ℂ)) := by
  classical
  let K : Set (Matrix N N ℂ) := Set.pi Set.univ
    (fun _ : N => Set.pi Set.univ (fun _ : N => Metric.closedBall (0 : ℂ) 1))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  have hc : IsClosed (Matrix.unitaryGroup N ℂ : Set (Matrix N N ℂ)) :=
    isClosed_unitary
  apply hK.of_isClosed_subset hc
  intro U hU
  change U ∈ K
  change U ∈ Set.pi Set.univ (fun _ : N => Set.pi Set.univ (fun _ : N => Metric.closedBall (0 : ℂ) 1))
  refine Set.mem_pi.mpr (fun i _ => Set.mem_pi.mpr (fun j _ => ?_))
  simpa [Metric.mem_closedBall, dist_zero_right] using entry_norm_bound_of_unitary hU i j

local instance unitaryCompact : CompactSpace (Matrix.unitaryGroup N ℂ) :=
  isCompact_iff_compactSpace.mp compact_unitary

noncomputable def unitaryHaarCompact : PositiveCompacts (Matrix.unitaryGroup N ℂ) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

noncomputable def unitaryHaar : Measure (Matrix.unitaryGroup N ℂ) :=
  haarMeasure unitaryHaarCompact

theorem unitaryHaar_probability : IsProbabilityMeasure (unitaryHaar (N := N)) := by
  constructor
  exact haarMeasure_self (K₀ := unitaryHaarCompact)

theorem unitaryHaar_left : (unitaryHaar (N := N)).IsMulLeftInvariant := by
  unfold unitaryHaar
  infer_instance

theorem unitaryHaar_right : (unitaryHaar (N := N)).IsMulRightInvariant := by
  letI := unitaryHaar_probability (N := N)
  letI := unitaryHaar_left (N := N)
  constructor
  intro g
  let ν := Measure.map (· * g) (unitaryHaar (N := N))
  have hν : ν Set.univ = 1 := by
    dsimp [ν]
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  letI : ν.IsMulLeftInvariant := by dsimp [ν]; infer_instance
  have h : haarMeasure (unitaryHaarCompact (N := N)) = ν :=
    (haarMeasure_eq_iff _ ν).mpr hν
  exact h.symm

theorem actual_unitary_lattice_probability (β : ℝ) :
    IsProbabilityMeasure (normalizedWilson (unitaryHaar (N := N)) d L β) := by
  letI := unitaryHaar_probability (N := N)
  exact normalizedWilson_probability unitaryHaar β

theorem actual_unitary_gauge_invariance (β : ℝ)
    {O : ElosP d L (Matrix.unitaryGroup N ℂ) → ℝ≥0∞}
    (hO : Measurable O) (g : Calibre d L (Matrix.unitaryGroup N ℂ)) :
    ∫⁻ V, O (acaoP g V) ∂(normalizedWilson unitaryHaar d L β) =
    ∫⁻ V, O V ∂(normalizedWilson unitaryHaar d L β) := by
  letI := unitaryHaar_probability (N := N)
  letI := unitaryHaar_left (N := N)
  letI := unitaryHaar_right (N := N)
  exact normalized_gauge_invariance unitaryHaar β hO g

#print axioms continuous_reTr
#print axioms measurable_reTr
#print axioms abs_reTr_le
#print axioms measurable_unitary_weight
#print axioms abs_wilson_le
#print axioms weight_bounds
#print axioms partition_bounds
#print axioms partition_pos_finite
#print axioms unitary_consumer
#print axioms normalizedWilson_probability
#print axioms normalized_gauge_invariance
#print axioms compact_unitary
#print axioms unitaryHaar_probability
#print axioms unitaryHaar_left
#print axioms unitaryHaar_right
#print axioms actual_unitary_lattice_probability
#print axioms actual_unitary_gauge_invariance
end ATK.UnitaryWilsonProducer
