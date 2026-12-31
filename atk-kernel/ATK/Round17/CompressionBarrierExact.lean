import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
namespace NavierStokes.LRE
variable {C D : Type}
def NonInjective (pi : C → D) : Prop :=
  ∃ x y : C, x ≠ y ∧ pi x = pi y
def ControlsResidual (pi : C → D) (R : C → ℝ) (F : D → ℝ) : Prop :=
  ∀ x : C, R x ≤ F (pi x)

theorem residual_variation_implies_noninjective (pi : C → D) (R : C → ℝ)
    (hR : ∃ x y : C, pi x = pi y ∧ R x ≠ R y) : NonInjective pi := by
  obtain ⟨x,y,hpi,hne⟩ := hR
  exact ⟨x,y,fun h => hne (congrArg R h),hpi⟩

def counterResidual : Bool → ℝ := fun b => if b then 1 else 0
theorem counter_variation : ∃ x y : Bool, (fun _ : Bool => ()) x = () ∧ counterResidual x ≠ counterResidual y := by
  exact ⟨true,false,rfl,by norm_num [counterResidual]⟩

theorem compression_barrier_refuted :
    ¬ (∀ {C D : Type} (pi : C → D) (R : C → ℝ) (F : D → ℝ),
      (∃ x y : C, pi x = pi y ∧ R x ≠ R y) → ¬ ControlsResidual pi R F) := by
  intro h
  have hv : ∃ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y ∧
    counterResidual x ≠ counterResidual y := counter_variation
  apply h (fun _ : Bool => ()) counterResidual (fun _ => 1) hv
  intro b
  cases b <;> norm_num [counterResidual]

theorem compression_barrier_with_noninjective_refuted :
    ¬ (∀ {C D : Type} (pi : C → D) (R : C → ℝ) (F : D → ℝ),
      NonInjective pi → (∃ x y : C, pi x = pi y ∧ R x ≠ R y) → ¬ ControlsResidual pi R F) := by
  intro h
  exact compression_barrier_refuted (fun pi R F hv => h pi R F (residual_variation_implies_noninjective pi R hv) hv)

-- Valid replacement exactly characterizes failure for a fixed F.
theorem no_control_iff_violation (pi : C → D) (R : C → ℝ) (F : D → ℝ) :
    ¬ ControlsResidual pi R F ↔ ∃ x, F (pi x) < R x := by
  unfold ControlsResidual
  push_neg
  rfl

-- Necessary and sufficient condition for some upper bound on all fibres.
-- No injectivity assumptions or continuity assumptions.
theorem exists_control_iff_fibers_bounded (pi : C → D) (R : C → ℝ) :
    (∃ F : D → ℝ, ControlsResidual pi R F) ↔
      ∀ d : D, ∃ B : ℝ, ∀ x : C, pi x = d → R x ≤ B := by
  classical
  constructor
  · rintro ⟨F,hF⟩ d
    exact ⟨F d, fun x hx => by simpa [hx] using hF x⟩
  · intro h
    choose F hF using h
    exact ⟨F,fun x => hF (pi x) x rfl⟩

theorem no_control_iff_unbounded_fiber (pi : C → D) (R : C → ℝ) :
    (¬ ∃ F : D → ℝ, ControlsResidual pi R F) ↔
      ∃ d : D, ∀ B : ℝ, ∃ x : C, pi x = d ∧ B < R x := by
  rw [exists_control_iff_fibers_bounded]
  push_neg
  rfl

#print axioms residual_variation_implies_noninjective
#print axioms counter_variation
#print axioms compression_barrier_refuted
#print axioms compression_barrier_with_noninjective_refuted
#print axioms no_control_iff_violation
#print axioms exists_control_iff_fibers_bounded
#print axioms no_control_iff_unbounded_fiber
end NavierStokes.LRE
