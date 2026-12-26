import ATK.D256Tail.WeightedBVector
import ATK.D256Tail.CertD256Boundary
open Finset
namespace ATK.D256Tail
/-- Only the quadratic Gram envelope remains after the exact historical b-vector sum. -/
theorem finiteUpper_of_quad
    (hq : ATK.OmegaGramRho.quad (approxG 256) historicalC ≤ (9917453062068:ℝ)/10^13) :
    FiniteUpperD256 := by
  unfold FiniteUpperD256
  linarith [historical_weighted_b_bounds.1]

theorem certD256_of_quad
    (hq : ATK.OmegaGramRho.quad (approxG 256) historicalC ≤ (9917453062068:ℝ)/10^13) :
    ATK.ProdutorO1.CertD256 :=
  certD256_of_finiteUpper (finiteUpper_of_quad hq)

#print axioms finiteUpper_of_quad
#print axioms certD256_of_quad
end ATK.D256Tail
