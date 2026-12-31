import ATK.BSDCompletionSpectralCompare20261230
import ATK.BSDEllipticSpectralResidueLift20261231
open Classical IsDedekindDomain HeightOneSpectrum NumberField
open scoped NNReal Valued WithZero
open ATK.BSDEllipticLocalSpectralValuation ATK.BSDEllipticSpectralResidueLift
namespace ATK.BSDCompletionLiesOver
variable {L : Type*} [Field L] [NumberField L] [Algebra ℚ L]
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]

noncomputable def completionRange : IntermediateField (v.adicCompletion ℚ)
    (AlgebraicClosure (v.adicCompletion ℚ)) := by
  letI := completionAlgebra v w
  exact (completionEmbedding v w).fieldRange

noncomputable def completionRangeEquiv :
    letI := completionAlgebra v w
    w.adicCompletion L ≃ₐ[v.adicCompletion ℚ] completionRange v w := by
  letI := completionAlgebra v w
  exact (completionEmbedding v w).equivFieldRange

instance completionRange_finite :
    FiniteDimensional (v.adicCompletion ℚ) (completionRange v w) := by
  letI := completionAlgebra v w
  letI := completion_finite v w
  exact FiniteDimensional.of_surjective (completionRangeEquiv v w).toLinearMap
    (completionRangeEquiv v w).surjective

noncomputable def rangeAut (τ : L ≃ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L (τ x) = w.valuation L x) :
    completionRange v w ≃ₐ[v.adicCompletion ℚ] completionRange v w := by
  letI := completionAlgebra v w
  exact ((completionRangeEquiv v w).symm.trans (completedAlgAut v w τ hτ)).trans
    (completionRangeEquiv v w)

theorem rangeAut_on_image (τ : L ≃ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L (τ x) = w.valuation L x)
    (x : w.adicCompletion L) :
    rangeAut v w τ hτ (completionRangeEquiv v w x) =
      completionRangeEquiv v w (completedAut w τ hτ x) := by
  letI := completionAlgebra v w
  simp [rangeAut,completedAlgAut]

theorem rangeAut_residue_small (τ : L ≃ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L (τ x) = w.valuation L x)
    (hr : ∀ a : L, w.valuation L a ≤ 1 → w.valuation L (τ a-a) < 1)
    (x : completionRange v w)
    (hx : spectralValuation (v.adicCompletion ℚ) (completionRange v w) x ≤ 1) :
    spectralValuation (v.adicCompletion ℚ) (completionRange v w)
      (rangeAut v w τ hτ x-x) < 1 := by
  letI := completionAlgebra v w
  let B := v.adicCompletion ℚ
  let A := AlgebraicClosure B
  let M := completionRange v w
  obtain ⟨a,rfl⟩ := (completionRangeEquiv v w).surjective x
  rw [rangeAut_on_image]
  rw [←spectralValuation_tower B M A] at hx ⊢
  change spectralValuation B A (completionEmbedding v w a) ≤ 1 at hx
  change spectralValuation B A
    (completionEmbedding v w (completedAut w τ hτ a) - completionEmbedding v w a) < 1
  exact completionEmbedding_residue_small v w τ hτ hr a hx

#print axioms completionRange
#print axioms completionRangeEquiv
#print axioms completionRange_finite
#print axioms rangeAut
#print axioms rangeAut_on_image
#print axioms rangeAut_residue_small
end ATK.BSDCompletionLiesOver
