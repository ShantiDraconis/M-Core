import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

open scoped ENNReal
noncomputable section
open MeasureTheory Filter
structure ProjectionSystem where
  C : Type*
  [mC : MeasurableSpace C]
  D : Type*
  [mD : MeasurableSpace D]
  π : C → D
  π_meas : Measurable π
  R : C → ℝ≥0∞
  R_meas : Measurable R
attribute [instance] ProjectionSystem.mC ProjectionSystem.mD

def FiberOver (sys : ProjectionSystem) (d : sys.D) : Set sys.C :=
  {u : sys.C | sys.π u = d}

namespace ProjectionSystem
variable (sys : ProjectionSystem) (μ : Measure sys.C)
def ControlledBy : Prop :=
  ∃ (F : sys.D → ℝ≥0∞), Measurable F ∧ ∀ᵐ u ∂μ, sys.R u ≤ F (sys.π u)
def ControlledByEverywhere : Prop :=
  ∃ (F : sys.D → ℝ≥0∞), Measurable F ∧ ∀ u : sys.C, sys.R u ≤ F (sys.π u)
theorem controlled_everywhere_implies_ae :
    ControlledByEverywhere sys → ControlledBy sys μ := by
  intro ⟨F,hF_meas,hF_bound⟩
  use F,hF_meas
  exact Filter.Eventually.of_forall hF_bound

def NonControl : Prop := ¬ ControlledBy sys μ

theorem controlled_everywhere_top : ControlledByEverywhere sys :=
  ⟨fun _ => ⊤, measurable_const, fun _ => le_top⟩

theorem controlled_top : ControlledBy sys μ :=
  controlled_everywhere_implies_ae sys μ (controlled_everywhere_top sys)

theorem noncontrol_refuted : ¬ NonControl sys μ :=
  fun h => h (controlled_top sys μ)

theorem exists_measure_noncontrol_refuted :
    ¬ ∃ μ : Measure sys.C, NonControl sys μ :=
  fun ⟨m,h⟩ => noncontrol_refuted sys m h

theorem top_violation_empty : {u : sys.C | (⊤ : ℝ≥0∞) < sys.R u} = ∅ := by
  ext u
  simp

theorem noncontrol_positive_violation (h : NonControl sys μ) :
    ∀ (F : sys.D → ℝ≥0∞), Measurable F →
      μ {u : sys.C | F (sys.π u) < sys.R u} > 0 :=
  False.elim (noncontrol_refuted sys μ h)

def pushforwardMeasure : Measure sys.D := Measure.map sys.π μ
def EssentiallyNonInjective : Prop :=
  ∀ᵐ d ∂(pushforwardMeasure sys μ),
    ∃ (u v : sys.C), u ≠ v ∧
      u ∈ FiberOver sys d ∧ v ∈ FiberOver sys d ∧ sys.R u ≠ sys.R v

-- Changed definition: a bound is finite, so the original trivial top witness is excluded.
def FiniteControlledEverywhere : Prop :=
  ∃ F : sys.D → ℝ≥0∞, Measurable F ∧ (∀ d, F d < ⊤) ∧
    ∀ u, sys.R u ≤ F (sys.π u)

theorem finite_control_of_uniform_bound (M : ℝ≥0∞) (hM : M < ⊤)
    (h : ∀ u, sys.R u ≤ M) : FiniteControlledEverywhere sys :=
  ⟨fun _ => M,measurable_const,fun _ => hM,h⟩

theorem finite_control_excludes_unbounded_fiber
    (h : FiniteControlledEverywhere sys) (d : sys.D) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ u, sys.π u = d → sys.R u ≤ M := by
  obtain ⟨F,hF,hfin,hbound⟩ := h
  exact ⟨F d,hfin d,fun u hu => hu ▸ (hbound u)⟩

#print axioms controlled_everywhere_implies_ae
#print axioms controlled_everywhere_top
#print axioms controlled_top
#print axioms noncontrol_refuted
#print axioms exists_measure_noncontrol_refuted
#print axioms top_violation_empty
#print axioms noncontrol_positive_violation
#print axioms finite_control_of_uniform_bound
#print axioms finite_control_excludes_unbounded_fiber
end ProjectionSystem

namespace LREFiniteExample
def finiteSystem : ProjectionSystem where
  C := Bool
  mC := ⊤
  D := Unit
  mD := ⊤
  π := fun _ => ()
  π_meas := by intro s _; trivial
  R := fun b => if b then 1 else 0
  R_meas := by intro s _; trivial

theorem every_fiber_has_distinct_residues :
    ∀ d : finiteSystem.D, ∃ (u v : finiteSystem.C), u ≠ v ∧
      u ∈ FiberOver finiteSystem d ∧ v ∈ FiberOver finiteSystem d ∧
      finiteSystem.R u ≠ finiteSystem.R v := by
  intro d
  cases d
  refine ⟨false,true,?_,?_,?_,?_⟩
  · intro h; cases h
  · rfl
  · rfl
  · simp [finiteSystem]

theorem essentially_noninjective_all_measures (μ : Measure finiteSystem.C) :
    ProjectionSystem.EssentiallyNonInjective finiteSystem μ :=
  Filter.Eventually.of_forall every_fiber_has_distinct_residues

theorem finite_bound : ProjectionSystem.FiniteControlledEverywhere finiteSystem := by
  apply ProjectionSystem.finite_control_of_uniform_bound finiteSystem 1 (by simp)
  intro u
  cases u <;> simp [finiteSystem]

theorem noninjectivity_does_not_imply_nc (μ : Measure finiteSystem.C) :
    ProjectionSystem.EssentiallyNonInjective finiteSystem μ ∧
    ¬ ProjectionSystem.NonControl finiteSystem μ :=
  ⟨essentially_noninjective_all_measures μ,ProjectionSystem.noncontrol_refuted _ _⟩

#print axioms every_fiber_has_distinct_residues
#print axioms essentially_noninjective_all_measures
#print axioms finite_bound
#print axioms noninjectivity_does_not_imply_nc
end LREFiniteExample
