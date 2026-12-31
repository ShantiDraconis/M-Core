import ATK.BealOddPrimeSumChannel20261231

namespace ATK.BealFermatDescent

/-- The LEGI residue carries all three repeated-prime orientations, without
dropping any of the earlier exact restrictions. -/
def ExclusaoResidualDescidaAllPrimeOrientations : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z → Q4UnifiedPrimeRestriction a b c x y z →
    Q4CubicLiftSupportRestriction a b c x y z →
    UnitBaseRestriction a b c x y z → RegularExponentRestriction x y z →
    Q4OddEvenEvenExclusion a b c x y z → OutputPrimeSpectrumRestriction c x y →
    ATK.BealOddPrimeResidualConsumer.OddPrimeRestriction a b c x y z →
    ATK.BealOddPrimeSumChannel.SumPrimeRestriction c x y → a^x+b^y ≠ c^z

theorem integrated_iff_all_prime_orientations :
    ExclusaoResidualDescidaIntegrated ↔ ExclusaoResidualDescidaAllPrimeOrientations := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff
      (ATK.BealOddPrimeSumChannel.sum_prime_restriction_of_solution ha hb hc hz hab hEq) hEq

theorem descent_iff_all_prime_orientations : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaAllPrimeOrientations :=
  descent_iff_integrated.trans integrated_iff_all_prime_orientations

#print axioms integrated_iff_all_prime_orientations
#print axioms descent_iff_all_prime_orientations
end ATK.BealFermatDescent
