import ATK.BSDEllipticSelmerQuotient20261230
import ATK.BSDEllipticThreeDivisible20261230
open Field Classical
namespace ATK.BSDEllipticSelmerSmoothNumbers
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticThreeDivisible

/-- Actual Selmer quotient surjects onto Sha[2^a 3^b] with no residual geometric
division assumption, by the exact duplication/triplication producers. -/
theorem selmer_two_three_pow_to_sha_surjective (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (a b : ℕ) :
    Function.Surjective (selmerToSha E (2^a*3^b)) :=
  selmerToSha_surjective_of_division E (2^a*3^b) (pontosBar_two_three_pow_divisible E a b)

/-- Multiplication by a product on actual geometric points agrees with
composition, including the identity point. -/
theorem multiplication_comp (E : WeierstrassCurve ℚ) (m n : ℕ)
    (P : PontosBar E ℚ) : (m*n) • P = m • (n • P) := mul_smul _ _ _

#print axioms selmer_two_three_pow_to_sha_surjective
#print axioms multiplication_comp
end ATK.BSDEllipticSelmerSmoothNumbers
