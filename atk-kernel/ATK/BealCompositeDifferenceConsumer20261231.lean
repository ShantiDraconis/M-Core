import ATK.BealCompositeDifference20261231
import ATK.BealPowerGapOriginalConsumer20261231
import ATK.Termos
namespace ATK.BealCompositeDifference
open ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic

def ExclusaoResidualDescidaCompositePrimePower : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) → ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z → Q4UnifiedPrimeRestriction a b c x y z →
    Q4CubicLiftSupportRestriction a b c x y z →
    UnitBaseRestriction a b c x y z → RegularExponentRestriction x y z →
    Q4OddEvenEvenExclusion a b c x y z → OutputPrimeSpectrumRestriction c x y →
    AllPrimePowerRestriction a b c x y z → DyadicDifferenceRestriction a b x y z →
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → PrimePowerCommonGcdRestriction a b x y z → a^x+b^y ≠ c^z




theorem power_gap_iff_composite_prime_power :
    ExclusaoResidualDescidaPowerGap ↔ ExclusaoResidualDescidaCompositePrimePower := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri
      hGap (prime_power_common_gcd_restriction_of_solution ha hb (by omega) (by omega) hab hEq) hEq

theorem descent_iff_composite_prime_power :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaCompositePrimePower :=
  descent_iff_power_gap.trans power_gap_iff_composite_prime_power

theorem original_producer_of_composite_prime_power (h : ExclusaoResidualDescidaCompositePrimePower) :
    ATK.Termos.Beal.produtor := descent_iff_composite_prime_power.mpr h

theorem replay_original_fecha (h : ExclusaoResidualDescidaCompositePrimePower) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_composite_prime_power h)

#print axioms power_gap_iff_composite_prime_power
#print axioms descent_iff_composite_prime_power
#print axioms original_producer_of_composite_prime_power
#print axioms replay_original_fecha
end ATK.BealCompositeDifference
