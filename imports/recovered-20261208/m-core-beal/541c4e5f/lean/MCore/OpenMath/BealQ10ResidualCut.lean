import MCore.OpenMath.BealQ10IntegratedCoprime

namespace MCore.OpenMath.BealQ10

theorem t54_all_from_primitive
    (H : SignedEqualPrimeQuarticExclusion)
    (oddPrime : ∀ p, OddPrimeExponent p → Odd p)
    (r : PrimitiveReducedCandidate)
    (h : OneFourEqualPrimes r.x r.y r.z) : False := by
  obtain ⟨hab,hac,hbc⟩ := primitive_pairwise r
  rcases h with ⟨hx,hp,hz⟩ | ⟨hy,hp,hz⟩ | ⟨hz,hp,hy⟩
  · have hn : r.a ^ 4 + r.b ^ r.y = r.c ^ r.y := by
      simpa [hx,hz] using r.equation
    have hi : (r.a : Int)^4 + (r.b : Int)^r.y = (r.c : Int)^r.y := by exact_mod_cast hn
    exact H (r.c : Int) (-(r.b : Int)) (r.a : Int) r.y
      (by positivity) (by have := r.b_pos; omega) (by positivity)
      (by simpa using hbc.symm) hp
      (signed_orientation _ _ _ _ (oddPrime _ hp) hi)
  · have hn : r.b ^ 4 + r.a ^ r.x = r.c ^ r.x := by
      simpa [hy,hz,Nat.add_comm] using r.equation
    have hi : (r.b : Int)^4 + (r.a : Int)^r.x = (r.c : Int)^r.x := by exact_mod_cast hn
    exact H (r.c : Int) (-(r.a : Int)) (r.b : Int) r.x
      (by positivity) (by have := r.a_pos; omega) (by positivity)
      (by simpa using hac.symm) hp
      (signed_orientation _ _ _ _ (oddPrime _ hp) hi)
  · exact t54_rhs_from_primitive H r hp hy hz

def ResidualFamilies (r : PrimitiveReducedCandidate) : Prop :=
  OneFourDistinctPrimes r.x r.y r.z ∨
  TwoEqualOddPrimes r.x r.y r.z ∨
  ThreeDistinctOddPrimes r.x r.y r.z

theorem residual_cut
    (H3 : QuarticCubeExclusion) (H4 : SquareQuarticExclusion)
    (HD : QuarticDifferenceExclusion) (HE : SignedEqualPrimeQuarticExclusion)
    (oddPrime : ∀ p, OddPrimeExponent p → Odd p)
    (equal : ∀ r : PrimitiveReducedCandidate, EqualOddPrime r.x r.y r.z → False)
    (r : PrimitiveReducedCandidate) : ResidualFamilies r := by
  rcases primitiveReduced_seven_family r with h|h|h|h|h|h|h
  · exact False.elim (allFour_eliminated_mathlib r.toReducedCandidate h)
  · exact False.elim (equal r h)
  · exact False.elim (t53_from_primitive H3 H4 HD r h)
  · exact False.elim (t54_all_from_primitive HE oddPrime r h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#print axioms MCore.OpenMath.BealQ10.residual_cut
end MCore.OpenMath.BealQ10
