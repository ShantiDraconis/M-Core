import MCore.OpenMath.BealQ10ResidualCut

namespace MCore.OpenMath.BealQ10

structure ResidualCutCertificate : Prop where
  t55 : ∀ r : PrimitiveReducedCandidate,
    OneFourDistinctPrimes r.x r.y r.z → False
  t56 : ∀ r : PrimitiveReducedCandidate,
    TwoEqualOddPrimes r.x r.y r.z → False
  t57 : ∀ r : PrimitiveReducedCandidate,
    ThreeDistinctOddPrimes r.x r.y r.z → False

theorem residual_terminal
    (H3 : QuarticCubeExclusion) (H4 : SquareQuarticExclusion)
    (HD : QuarticDifferenceExclusion) (HE : SignedEqualPrimeQuarticExclusion)
    (oddPrime : ∀ p, OddPrimeExponent p → Odd p)
    (equal : ∀ r : PrimitiveReducedCandidate, EqualOddPrime r.x r.y r.z → False)
    (K : ResidualCutCertificate) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion := by
  intro d hd
  rcases primitive_to_primitiveReduced d hd with ⟨r⟩
  rcases residual_cut H3 H4 HD HE oddPrime equal r with h | h | h
  · exact K.t55 r h
  · exact K.t56 r h
  · exact K.t57 r h

#print axioms MCore.OpenMath.BealQ10.residual_terminal
end MCore.OpenMath.BealQ10
