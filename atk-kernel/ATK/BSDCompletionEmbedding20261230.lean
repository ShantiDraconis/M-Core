import ATK.BSDCompletionLiesOver20261230
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open Classical IsDedekindDomain HeightOneSpectrum NumberField
namespace ATK.BSDCompletionLiesOver
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]

theorem completion_tower :
    letI := completionAlgebra v w
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := by
  letI := completionAlgebra v w
  exact IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K (w.adicCompletion L) x =
      completionMap v w (algebraMap K (v.adicCompletion K) x)
    rw [completionMap_on_field,IsScalarTower.algebraMap_apply K L (w.adicCompletion L)]

/-- Embed the actual finite extension of completions into the algebraic closure
of the base completion, with the algebra structure constructed above. -/
noncomputable def completionEmbedding :
    letI := completionAlgebra v w
    w.adicCompletion L →ₐ[v.adicCompletion K] AlgebraicClosure (v.adicCompletion K) := by
  letI := completionAlgebra v w
  letI := completion_finite v w
  exact IsAlgClosed.lift

noncomputable def fieldEmbedding :
    L →ₐ[K] AlgebraicClosure (v.adicCompletion K) := by
  letI := completionAlgebra v w
  letI := completion_tower v w
  exact ((completionEmbedding v w).restrictScalars K).comp (Algebra.ofId L (w.adicCompletion L) |>.restrictScalars K)

theorem fieldEmbedding_apply (x : L) :
    fieldEmbedding v w x =
      completionEmbedding v w (algebraMap L (w.adicCompletion L) x) := rfl

section Global
variable (F : IntermediateField K (AlgebraicClosure K)) [NumberField F]
variable (wF : HeightOneSpectrum (𝓞 F)) [wF.asIdeal.LiesOver v.asIdeal]

/-- The embedding of the finite field is extended to the entire chosen global
algebraic closure, not replaced by a new unrelated local field. -/
noncomputable def globalClosureEmbedding :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := by
  letI : Algebra F (AlgebraicClosure (v.adicCompletion K)) :=
    (fieldEmbedding v wF).toRingHom.toAlgebra
  letI : IsScalarTower K F (AlgebraicClosure (v.adicCompletion K)) :=
    IsScalarTower.of_algebraMap_eq (fun x => (fieldEmbedding v wF).commutes x |>.symm)
  letI : Algebra.IsAlgebraic F (AlgebraicClosure K) :=
    inferInstance
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[F] AlgebraicClosure (v.adicCompletion K)).restrictScalars K

theorem globalClosureEmbedding_on_field (x : F) :
    globalClosureEmbedding v F wF (x : AlgebraicClosure K) = fieldEmbedding v wF x := by
  unfold globalClosureEmbedding
  letI : Algebra F (AlgebraicClosure (v.adicCompletion K)) :=
    (fieldEmbedding v wF).toRingHom.toAlgebra
  letI : IsScalarTower K F (AlgebraicClosure (v.adicCompletion K)) :=
    IsScalarTower.of_algebraMap_eq (fun x => (fieldEmbedding v wF).commutes x |>.symm)
  letI : Algebra.IsAlgebraic F (AlgebraicClosure K) := inferInstance
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[F] AlgebraicClosure (v.adicCompletion K)).commutes x
end Global

#print axioms completion_tower
#print axioms completionEmbedding
#print axioms fieldEmbedding
#print axioms fieldEmbedding_apply
#print axioms globalClosureEmbedding
#print axioms globalClosureEmbedding_on_field
end ATK.BSDCompletionLiesOver
