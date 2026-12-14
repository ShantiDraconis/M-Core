import ATK.Closure.ExactCoverage
namespace SDLogic
theorem exact_residual {I : Type*} [Fintype I] (v : I → Bool) :
    ATK.Closure.ExactCoverage.residual v = 0 ↔ ∀ i, v i = true :=
  ATK.Closure.ExactCoverage.zero_iff v
end SDLogic
#print axioms SDLogic.exact_residual
