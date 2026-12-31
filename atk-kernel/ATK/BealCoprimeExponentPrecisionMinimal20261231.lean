import ATK.BealCoprimeExponentPrecisionStrict20261231

namespace ATK.BealCoprimeExponentPrecision
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentResidue

/-- The full precision restriction entails the prime-only restriction.
All four orientations keep exactly the same signed residues, and positivity
of the original exponents ensures each prime divisor is a powered divisor. -/
theorem precision_implies_coprime_power {a b c x y z : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h : PrecisionRestriction a b c x y z) :
    CoprimePowerRestriction a b c x y z := by
  intro l hp
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨hla,hcop⟩
    obtain ⟨t,_,hb,hc⟩ := (h l).1 ⟨dvd_pow hla hx.ne',hcop⟩
    exact ⟨t,hb,hc⟩
  · rintro ⟨hlb,hcop⟩
    obtain ⟨t,_,ha,hc⟩ := (h l).2.1 ⟨dvd_pow hlb hy.ne',hcop⟩
    exact ⟨t,ha,hc⟩
  · rintro ⟨hlc,hcop,hodd⟩
    obtain ⟨t,_,ha,hb⟩ := (h l).2.2.1 ⟨dvd_pow hlc hz.ne',hcop,hodd⟩
    exact ⟨t,ha,hb⟩
  · rintro ⟨hlc,hcop,hodd⟩
    obtain ⟨t,_,ha,hb⟩ := (h l).2.2.2 ⟨dvd_pow hlc hz.ne',hcop,hodd⟩
    exact ⟨t,ha,hb⟩

/-- Pointwise redundancy: adjoining the prime-only clause does not change
the parameter domain. This is a statement about actual restrictions,
not merely equivalence of overall conjectures. -/
theorem precision_and_prime_iff_precision {a b c x y z : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (CoprimePowerRestriction a b c x y z ∧ PrecisionRestriction a b c x y z) ↔
      PrecisionRestriction a b c x y z :=
  ⟨And.right,fun h => ⟨precision_implies_coprime_power hx hy hz h,h⟩⟩

def ExclusaoResidualDescidaPrecisionMinimal : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → a^x+b^y ≠ c^z


/-- Exact original consumer replay with the genuinely redundant prime-only
hypothesis removed. Other historical filters are retained. -/
theorem precision_iff_minimal :
    ExclusaoResidualDescidaCoprimePrecision ↔ ExclusaoResidualDescidaPrecisionMinimal := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662
      (precision_implies_coprime_power (by omega) (by omega) (by omega) hPrec) hPrec
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 _ hPrec
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec

theorem descent_iff_precision_minimal :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaPrecisionMinimal :=
  descent_iff_coprime_precision.trans precision_iff_minimal

#print axioms precision_implies_coprime_power
#print axioms precision_and_prime_iff_precision
#print axioms precision_iff_minimal
#print axioms descent_iff_precision_minimal
end ATK.BealCoprimeExponentPrecision
