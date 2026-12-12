import Mathlib

namespace ATK.Intersections.HodgeLDAR

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def Detects (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (A : Submodule ℚ V) : Prop :=
  ∀ r : V, r ≠ 0 → ∃ z : V, z ∈ A ∧ Q r z ≠ 0

theorem normalize (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (A : Submodule ℚ V)
    (r z : V) (hz : z ∈ A) (hn : Q r z ≠ 0) :
    ∃ w : V, w ∈ A ∧ Q r w = 1 := by
  refine ⟨(Q r z)⁻¹ • z, A.smul_mem _ hz, ?_⟩
  simp [map_smul, hn]

theorem no_orthogonal_residual (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (A : Submodule ℚ V) (h : Detects Q A) (r : V)
    (hr : ∀ z ∈ A, Q r z = 0) : r = 0 := by
  by_contra hn
  obtain ⟨z, hz, hne⟩ := h r hn
  exact hne (hr z hz)

theorem new_direction (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (A : Submodule ℚ V) (r z : V)
    (hr : ∀ w ∈ A, Q r w = 0) (hz : Q r z ≠ 0) :
    z ∉ A := fun h => hz (hr z h)

end ATK.Intersections.HodgeLDAR

#print axioms ATK.Intersections.HodgeLDAR.normalize
#print axioms ATK.Intersections.HodgeLDAR.no_orthogonal_residual
#print axioms ATK.Intersections.HodgeLDAR.new_direction
