import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Set
open scoped ENNReal

namespace ATK.FiberThresholdRepair

variable {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]

/-- Unlike the historical ENNReal bound, infinity cannot be used on
a set of positive source measure. No assumption of countable fibers. -/
def FiniteControl (π : C → D) (R : C → ℝ≥0∞) (μ : Measure C) : Prop :=
  ∃ F : D → ℝ≥0∞, Measurable F ∧
    ∀ᵐ u ∂μ, R u ≤ F (π u) ∧ F (π u) < ⊤

def FiniteNonControl (π : C → D) (R : C → ℝ≥0∞) (μ : Measure C) :=
  ¬ FiniteControl π R μ

theorem unrestricted_control (π : C → D) (R : C → ℝ≥0∞) (μ : Measure C) :
    ∃ F : D → ℝ≥0∞, Measurable F ∧ ∀ᵐ u ∂μ, R u ≤ F (π u) :=
  ⟨fun _ => ⊤, measurable_const, ae_of_all μ fun _ => le_top⟩

/-- Corrected threshold factorization. All natural thresholds simultaneously
give a measurable bound, genuinely finite on almost every source point. -/
theorem finiteControl_of_thresholds
    (π : C → D) (R : C → ℝ≥0∞) (μ : Measure C)
    (hR : ∀ᵐ u ∂μ, R u < ⊤)
    (h : ∀ n : ℕ, ∃ Q : D → Bool, Measurable Q ∧
      ∀ᵐ u ∂μ, (R u ≤ (n : ℝ≥0∞)) ↔ Q (π u) = true) :
    FiniteControl π R μ := by
  classical
  choose Q hQ heq using h
  let F : D → ℝ≥0∞ := fun d => ⨅ n : ℕ, if Q n d = true then (n : ℝ≥0∞) else ⊤
  have hm : Measurable F := by
    apply Measurable.iInf
    intro n
    exact Measurable.ite ((hQ n) (measurableSet_singleton true)) measurable_const measurable_const
  refine ⟨F, hm, ?_⟩
  filter_upwards [hR, ae_all_iff.mpr heq] with u hu hqu
  constructor
  · apply le_iInf
    intro n
    split
    · exact (hqu n).mpr (by assumption)
    · exact le_top
  · obtain ⟨n, hn⟩ := exists_nat_gt (R u).toReal
    have hrn : R u ≤ (n : ℝ≥0∞) := by
      have h := ENNReal.ofReal_le_ofReal (le_of_lt hn)
      simpa [ENNReal.ofReal_toReal hu.ne] using h
    have hF : F (π u) ≤ (n : ℝ≥0∞) := by
      exact (iInf_le (fun n : ℕ => if Q n (π u) = true then (n : ℝ≥0∞) else ⊤) n).trans (by simp [(hqu n).mp hrn])
    exact lt_of_le_of_lt hF (ENNReal.natCast_lt_top n)

theorem threshold_obstruction
    (π : C → D) (R : C → ℝ≥0∞) (μ : Measure C)
    (hR : ∀ᵐ u ∂μ, R u < ⊤) (hnc : FiniteNonControl π R μ) :
    ∃ n : ℕ, ¬ ∃ Q : D → Bool, Measurable Q ∧
      ∀ᵐ u ∂μ, (R u ≤ (n : ℝ≥0∞)) ↔ Q (π u) = true := by
  by_contra h
  push Not at h
  exact hnc (finiteControl_of_thresholds π R μ hR h)

theorem positive_violation
    (π : C → D) (R : C → ℝ≥0∞) (μ : Measure C)
    (h : FiniteNonControl π R μ) (F : D → ℝ≥0∞)
    (hm : Measurable F) (hF : ∀ᵐ u ∂μ, F (π u) < ⊤) :
    0 < μ {u | F (π u) < R u} := by
  by_contra hn
  have hz : μ {u | F (π u) < R u} = 0 := le_antisymm (le_of_not_gt hn) bot_le
  have hb : ∀ᵐ u ∂μ, R u ≤ F (π u) := by
    rw [ae_iff]
    simpa only [not_le] using hz
  apply h
  refine ⟨F, hm, ?_⟩
  filter_upwards [hb,hF] with u a b using ⟨a,b⟩

/-- The repaired predicate is not vacuous: the single fiber contains every natural number. -/
theorem count_unbounded :
    FiniteNonControl (fun _ : ℕ => ()) (fun n => (n : ℝ≥0∞)) Measure.count := by
  rintro ⟨F, _, hF⟩
  have hb := Measure.ae_count_iff.mp hF
  obtain ⟨n, hn⟩ := exists_nat_gt (F ()).toReal
  have h := ENNReal.toReal_mono (hb n).2.ne (hb n).1
  simp at h
  exact (not_lt_of_ge h) hn

/-- Non-injective fibers with different residues may still have a finite bound. -/
theorem count_two_control :
    FiniteControl (fun _ : Bool => ()) (fun b => if b then 1 else 0) Measure.count := by
  refine ⟨fun _ => 1, measurable_const, ae_of_all _ ?_⟩
  intro b
  cases b <;> simp

theorem count_two_noninjective :
    ∃ u v : Bool, u ≠ v ∧ (fun _ : Bool => ()) u = (fun _ : Bool => ()) v ∧
      (if u then (1 : ℝ≥0∞) else 0) ≠ (if v then 1 else 0) :=
  ⟨true, false, by decide, rfl, by simp⟩

end ATK.FiberThresholdRepair

#print axioms ATK.FiberThresholdRepair.unrestricted_control
#print axioms ATK.FiberThresholdRepair.finiteControl_of_thresholds
#print axioms ATK.FiberThresholdRepair.threshold_obstruction
#print axioms ATK.FiberThresholdRepair.positive_violation
#print axioms ATK.FiberThresholdRepair.count_unbounded
#print axioms ATK.FiberThresholdRepair.count_two_control
#print axioms ATK.FiberThresholdRepair.count_two_noninjective
