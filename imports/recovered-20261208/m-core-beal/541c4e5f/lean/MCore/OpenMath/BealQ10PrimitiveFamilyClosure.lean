import MCore.OpenMath.BealQ10PrimitiveReduced
import MCore.OpenMath.BealQ10SixFamilyMinCut

namespace MCore.OpenMath.BealQ10

structure PrimitiveSixFamilyCut : Prop where
  equalOddPrime : ∀ r : PrimitiveReducedCandidate, EqualOddPrime r.x r.y r.z → False
  twoFourPrime : ∀ r : PrimitiveReducedCandidate, TwoFourPrime r.x r.y r.z → False
  oneFourEqualPrimes : ∀ r : PrimitiveReducedCandidate, OneFourEqualPrimes r.x r.y r.z → False
  oneFourDistinctPrimes : ∀ r : PrimitiveReducedCandidate, OneFourDistinctPrimes r.x r.y r.z → False
  twoEqualOddPrimes : ∀ r : PrimitiveReducedCandidate, TwoEqualOddPrimes r.x r.y r.z → False
  threeDistinctOddPrimes : ∀ r : PrimitiveReducedCandidate, ThreeDistinctOddPrimes r.x r.y r.z → False

theorem primitiveCut_closes_Q10 (K : PrimitiveSixFamilyCut) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion := by
  intro d hd
  rcases primitive_to_primitiveReduced d hd with ⟨r⟩
  rcases primitiveReduced_seven_family r with h | h | h | h | h | h | h
  · exact allFour_eliminated_mathlib r.toReducedCandidate h
  · exact K.equalOddPrime r h
  · exact K.twoFourPrime r h
  · exact K.oneFourEqualPrimes r h
  · exact K.oneFourDistinctPrimes r h
  · exact K.twoEqualOddPrimes r h
  · exact K.threeDistinctOddPrimes r h

#print axioms MCore.OpenMath.BealQ10.primitiveCut_closes_Q10
end MCore.OpenMath.BealQ10
