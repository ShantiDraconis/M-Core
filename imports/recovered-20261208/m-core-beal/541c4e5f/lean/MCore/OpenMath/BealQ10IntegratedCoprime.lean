import MCore.OpenMath.BealQ10PairwiseCoprime
import MCore.OpenMath.BealQ10T54ExternalClosure

namespace MCore.OpenMath.BealQ10

theorem t53_from_primitive
    (H3 : QuarticCubeExclusion) (H4 : SquareQuarticExclusion)
    (HD : QuarticDifferenceExclusion)
    (r : PrimitiveReducedCandidate)
    (h : TwoFourPrime r.x r.y r.z) : False := by
  obtain ⟨hab, hac, hbc⟩ := primitive_pairwise r
  exact t53_external_closure H3 H4 HD r hab hac hbc h

theorem t54_rhs_from_primitive
    (H : SignedEqualPrimeQuarticExclusion)
    (r : PrimitiveReducedCandidate)
    (hp : OddPrimeExponent r.x)
    (hy : r.y = r.x) (hz : r.z = 4) : False :=
  t54_rhs_quartic H r hp hy hz (primitive_pairwise r).1

#print axioms MCore.OpenMath.BealQ10.t53_from_primitive
#print axioms MCore.OpenMath.BealQ10.t54_rhs_from_primitive
end MCore.OpenMath.BealQ10
