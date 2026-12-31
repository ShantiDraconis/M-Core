import ATK.HodgeHyperbolicQuadric20261231
import ATK.HodgeProjectiveRay20261230

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeHyperbolicQuadric20261231
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeEmbeddedQuadric20261231

variable {N : ℕ} {I : Type} [Fintype I] [Nonempty I]
variable (e : Fin (N+1) ≃ Option (Option I))

theorem quadricIdeal_homogeneous :
    (quadricIdeal e).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold quadricIdeal
  apply Ideal.homogeneous_span
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact ⟨2,quadricPolynomial_homogeneous e⟩

/-- This applies to the original actual variety and its actual closed
immersion.  Analytic points are the native projective analytification of
the embedding, not an independently selected model. -/
theorem embedded_quadric_pathConnected (W : VariedadeProjetivaLisa)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (quadricIdeal e)) :
    PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  change Set.range (fun x : W.X => (show ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ) from i x)) = _ at h
  have heq : Zeros (embeddingIdeal W N i).toIdeal = Zeros (quadricIdeal e) := by
    exact (embeddedRay_preimage W N i).symm.trans
      ((congrArg (Set.preimage (analyticToSpectrum (N := N))) h).trans
        (analyticToSpectrum_zeroLocus _ (quadricIdeal_homogeneous e)))
  rw [heq]
  exact pathConnected_hyperbolicQuadric e

#print axioms quadricIdeal_homogeneous
#print axioms embedded_quadric_pathConnected
end ATK.HodgeEmbeddedQuadric20261231
