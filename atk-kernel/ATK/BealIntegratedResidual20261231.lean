import ATK.BealOutputPrimeSpectrum20261230
import ATK.BealQ4OddEvenEvenLeaf20261231
import ATK.BealOddPrimeResidualConsumer20261231

namespace ATK.BealFermatDescent

/-- Combined residual: independent infinite descent, exact prime order
and repeated-prime cyclotomic support, retaining every earlier filter. -/
def ExclusaoResidualDescidaIntegrated : Prop :=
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
    ATK.BealOddPrimeResidualConsumer.OddPrimeRestriction a b c x y z → a^x+b^y ≠ c^z

theorem regular_support_iff_integrated :
    ExclusaoResidualDescidaQ4ExactRegularSupport ↔ ExclusaoResidualDescidaIntegrated := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr _ _ _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr
      (q4_odd_even_even_exclusion_of_solution ha hb hc hab hEq)
      (output_prime_spectrum_of_solution (by omega) (by omega) (by omega) hab hEq)
      (ATK.BealOddPrimeResidualConsumer.odd_prime_restriction_of_solution ha hb (by omega) (by omega) hab hEq) hEq

theorem descent_iff_integrated : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaIntegrated :=
  descent_iff_regular_support.trans regular_support_iff_integrated

#print axioms regular_support_iff_integrated
#print axioms descent_iff_integrated
end ATK.BealFermatDescent
