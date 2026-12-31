import ATK.BSDShaTorsion
import ATK.BSDShaPrimaryTransport
namespace ATK.BSDShaTorsion
open ATK.BSDRefinada
theorem sha_finite_of_factorization_bound_no_torsion
    (E : WeierstrassCurve ℚ) (X : ℕ)
    (layersFinite : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Finite {a : sha E // p ^ k • a = 0})
    (layersBound : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Nat.card {a : sha E // p ^ k • a = 0} ≤ p ^ X.factorization p) :
    Finite (sha E) :=
  ATK.BSDShaPrimaryTransport.sha_finite_of_factorization_bound E X (sha_torsion E) layersFinite layersBound
#print axioms sha_finite_of_factorization_bound_no_torsion
end ATK.BSDShaTorsion
