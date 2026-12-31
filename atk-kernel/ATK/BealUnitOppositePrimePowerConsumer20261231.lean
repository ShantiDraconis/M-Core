import ATK.BealUnitOddInitialSupport20261231

namespace ATK.BealUnitCompletePrimePower
open ATK.BealUnitOddInitialSupport ATK.BealConsecutivePowerDescent ATK.BealCompositeDifference
open ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic

/-- Entire opposite prime-power sector eliminated when a unit occurs. -/
def UnitOppositePrimePowerRestriction (a b : ℕ) : Prop :=
  (∀ p s : ℕ, p.Prime → 0<s → a=1 → b≠p^s) ∧
  (∀ p s : ℕ, p.Prime → 0<s → b=1 → a≠p^s)

theorem restriction_of_solution {a b c x y z : ℕ}
    (hc : 0<c) (hx : 2<x) (hy : 2<y) (hz : 2<z)
    (he : a^x+b^y=c^z) : UnitOppositePrimePowerRestriction a b := by
  constructor
  · intro p s hp hs ha hb
    rw [ha,one_pow,hb] at he
    exact unit_opposite_prime_power_excluded hp hs hc hy hz he
  · intro p s hp hs hb ha
    rw [hb,one_pow,ha,add_comm] at he
    exact unit_opposite_prime_power_excluded hp hs hc hx hz he

def ExclusaoResidualDescidaUnitCompletePrimePower : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → PrimePowerCommonGcdRestriction a b x y z → ConsecutivePowerRestriction a b c x y z → UnitOddInitialRestriction a b c x y z → UnitOppositePrimePowerRestriction a b → a^x+b^y ≠ c^z







theorem original_producer_of_unit_complete (h : ExclusaoResidualDescidaUnitCompletePrimePower) :
    ATK.Termos.Beal.produtor :=
  original_producer_of_unit_odd_initial (by
    intro a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hInit hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hInit
      (restriction_of_solution hc hx hy hz hEq) hEq)

theorem replay_original_fecha (h : ExclusaoResidualDescidaUnitCompletePrimePower) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_unit_complete h)

#print axioms restriction_of_solution
#print axioms original_producer_of_unit_complete
#print axioms replay_original_fecha
end ATK.BealUnitCompletePrimePower
