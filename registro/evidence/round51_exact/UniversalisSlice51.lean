import Mathlib.Basic.ENNReal.Basic
import Mathlib.Order.CompleteLattice.Basic

open Set
open scoped ENNReal
universe u v
namespace UniversalisStructuralis
structure ProjectiveSystem where
  /-- The total space - complete unobservable reality -/
  TotalSpace : Type u
  /-- The projected space - what our theories can describe -/
  ProjectedSpace : Type v
  /-- The projection map - information loss -/
  π : TotalSpace → ProjectedSpace
  /-- The structural residue - hidden information measure -/
  R : TotalSpace → ℝ≥0∞
  /-- Residual axiom: zero residue iff locally injective projection -/
  residual_axiom : ∀ t, R t = 0 ↔ 
    ∃ (U : Set TotalSpace) (hU : t ∈ U) (V : Set ProjectedSpace) (hV : π t ∈ V),
      Set.MapsTo π U V ∧ Set.InjOn π U

/-- The structural curvature: supremum of the residue across all points -/
noncomputable def curvature (M : ProjectiveSystem) : ℝ≥0∞ :=
  ⨆ (t : M.TotalSpace), M.R t

/-- A global section is a continuous right inverse of the projection -/
def GlobalSection (M : ProjectiveSystem) (σ : M.ProjectedSpace → M.TotalSpace) : Prop :=
  ∀ d, M.π (σ d) = d


end UniversalisStructuralis
namespace UniversalisStructuralis
theorem singleton_local_injectivity (M : ProjectiveSystem) (t : M.TotalSpace) :
    ∃ (U : Set M.TotalSpace) (hU : t ∈ U) (V : Set M.ProjectedSpace) (hV : M.π t ∈ V),
      Set.MapsTo M.π U V ∧ Set.InjOn M.π U := by
  refine ⟨{t}, by simp, {M.π t}, by simp, ?_, ?_⟩
  · intro x hx
    simpa using congrArg M.π (Set.mem_singleton_iff.mp hx)
  · intro x hx y hy _
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm

theorem every_residual_zero (M : ProjectiveSystem) (t : M.TotalSpace) : M.R t = 0 :=
  (M.residual_axiom t).mpr (singleton_local_injectivity M t)

theorem every_curvature_zero (M : ProjectiveSystem) : curvature M = 0 := by
  unfold curvature
  exact le_antisymm (iSup_le (fun t => (every_residual_zero M t).le)) zero_le

theorem five_curvatures (A B C D E : ProjectiveSystem) :
    curvature A = 0 ∧ curvature B = 0 ∧ curvature C = 0 ∧ curvature D = 0 ∧ curvature E = 0 :=
  ⟨every_curvature_zero A,every_curvature_zero B,every_curvature_zero C,every_curvature_zero D,every_curvature_zero E⟩

theorem interdependence_no_premises : ∃ (κ_universal : ℝ≥0∞), κ_universal = 0 := ⟨0,rfl⟩

theorem interdependence_replay (A B C D E : ProjectiveSystem) :
    (curvature A = 0 ∧ curvature B = 0 ∧ curvature C = 0 ∧ curvature D = 0 ∧ curvature E = 0) →
      ∃ (κ_universal : ℝ≥0∞), κ_universal = 0 :=
  fun _ => interdependence_no_premises

end UniversalisStructuralis
#print axioms UniversalisStructuralis.singleton_local_injectivity
#print axioms UniversalisStructuralis.every_residual_zero
#print axioms UniversalisStructuralis.every_curvature_zero
#print axioms UniversalisStructuralis.five_curvatures
#print axioms UniversalisStructuralis.interdependence_no_premises
#print axioms UniversalisStructuralis.interdependence_replay
