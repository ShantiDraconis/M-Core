import ATK.BealPowerGapBounds20261231
import ATK.Termos
namespace ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic

def ExclusaoResidualDescidaPowerGap : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → a^x+b^y ≠ c^z




theorem triadic_iff_power_gap :
    ExclusaoResidualDescidaTriadic ↔ ExclusaoResidualDescidaPowerGap := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri
      (gap_restriction_of_solution ha hb hEq) hEq

theorem descent_iff_power_gap : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaPowerGap :=
  descent_iff_triadic.trans triadic_iff_power_gap

theorem original_producer_of_power_gap (h : ExclusaoResidualDescidaPowerGap) :
    ATK.Termos.Beal.produtor := descent_iff_power_gap.mpr h

theorem replay_original_fecha (h : ExclusaoResidualDescidaPowerGap) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_power_gap h)

#print axioms triadic_iff_power_gap
#print axioms descent_iff_power_gap
#print axioms original_producer_of_power_gap
#print axioms replay_original_fecha
end ATK.BealPowerGapBounds
