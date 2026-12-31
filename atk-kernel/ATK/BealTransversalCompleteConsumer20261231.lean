import ATK.BealTransversalInitialConsumer20261231
import ATK.BealUnitOppositePrimePowerConsumer20261231
namespace ATK.BealTransversalInitialConsumer
open ATK.BealUnitCompletePrimePower
open ATK.BealUnitOddInitialSupport ATK.BealConsecutivePowerDescent ATK.BealCompositeDifference
open ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic
open ATK.BealResidual ATK.BealReduction
def ExclusaoResidualInitialTransversalComplete : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → PrimePowerCommonGcdRestriction a b x y z → ConsecutivePowerRestriction a b c x y z → UnitOddInitialRestriction a b c x y z → UnitOppositePrimePowerRestriction a b → InitialProductRestriction a b c x y → CrossValuationRestriction a b c x y z → a^x+b^y ≠ c^z







theorem original_producer_complete (h : ExclusaoResidualInitialTransversalComplete) :
    ATK.Termos.Beal.produtor :=
  ATK.BealUnitCompletePrimePower.original_producer_of_unit_complete (by
    intro a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hInit hUnitPow hEq
    have hac := coprime_ac_de_ab (by omega : 0<x) (by omega : 0<z) hEq hab
    have hbc := coprime_bc_de_ab (by omega : 0<y) (by omega : 0<z) hEq hab
    obtain ⟨hP,hR⟩ := initial_restrictions_of_solution ha hb hc hx hy hz hab hac hbc hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hInit
      hUnitPow hP hR hEq)

theorem replay_original_fecha_complete (h : ExclusaoResidualInitialTransversalComplete) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_complete h)

#print axioms original_producer_complete
#print axioms replay_original_fecha_complete
end ATK.BealTransversalInitialConsumer
