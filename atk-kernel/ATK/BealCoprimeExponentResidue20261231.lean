import ATK.BealSixSixTwoRecovered20261231
import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.Finite.Basic

namespace ATK.BealCoprimeExponentResidue
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference

/-- At a prime dividing one base, the other two residues have a common
root with the two complementary coprime exponents. Unlike repeated-prime
channels, this applies directly to distinct prime-exponent signatures. -/
def CoprimePowerRestriction (a b c x y z : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime →
    ((l∣a ∧ y.Coprime z) → ∃ t : ZMod l, (b : ZMod l)=t^z ∧ (c : ZMod l)=t^y) ∧
    ((l∣b ∧ x.Coprime z) → ∃ t : ZMod l, (a : ZMod l)=t^z ∧ (c : ZMod l)=t^x) ∧
    ((l∣c ∧ x.Coprime y ∧ Odd x) → ∃ t : ZMod l, -(a : ZMod l)=t^y ∧ (b : ZMod l)=t^x) ∧
    ((l∣c ∧ x.Coprime y ∧ Odd y) → ∃ t : ZMod l, (a : ZMod l)=t^y ∧ -(b : ZMod l)=t^x)

theorem coprime_power_restriction_of_solution {a b c x y z : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : a^x+b^y=c^z) :
    CoprimePowerRestriction a b c x y z := by
  intro l hp
  letI : Fact l.Prime := ⟨hp⟩
  have he : (a : ZMod l)^x+(b : ZMod l)^y=(c : ZMod l)^z := by
    simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod l)) h
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨hla,hcop⟩
    have ha := (ZMod.natCast_eq_zero_iff a l).mpr hla
    rw [ha,zero_pow hx.ne',zero_add] at he
    exact (pow_eq_pow_iff_of_coprime hcop).mp he
  · rintro ⟨hlb,hcop⟩
    have hb := (ZMod.natCast_eq_zero_iff b l).mpr hlb
    rw [hb,zero_pow hy.ne',add_zero] at he
    exact (pow_eq_pow_iff_of_coprime hcop).mp he
  · rintro ⟨hlc,hcop,hodd⟩
    have hc := (ZMod.natCast_eq_zero_iff c l).mpr hlc
    rw [hc,zero_pow hz.ne'] at he
    have hneg : (-(a : ZMod l))^x=(b : ZMod l)^y := by
      rw [hodd.neg_pow]
      linear_combination -he
    exact (pow_eq_pow_iff_of_coprime hcop).mp hneg
  · rintro ⟨hlc,hcop,hodd⟩
    have hc := (ZMod.natCast_eq_zero_iff c l).mpr hlc
    rw [hc,zero_pow hz.ne'] at he
    have hneg : (a : ZMod l)^x=(-(b : ZMod l))^y := by
      rw [hodd.neg_pow]
      linear_combination he
    exact (pow_eq_pow_iff_of_coprime hcop).mp hneg

def ExclusaoResidualDescidaCoprimePower : Prop :=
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
    SixSixTwoExclusion x y z → CoprimePowerRestriction a b c x y z → a^x+b^y ≠ c^z

theorem full_spectrum_six_two_iff_coprime_power :
    ExclusaoResidualDescidaFullSpectrumSixSixTwo ↔ ExclusaoResidualDescidaCoprimePower := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662
      (coprime_power_restriction_of_solution (by omega) (by omega) (by omega) hEq) hEq

theorem descent_iff_coprime_power :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaCoprimePower :=
  descent_iff_full_spectrum_six_six_two.trans full_spectrum_six_two_iff_coprime_power

#print axioms coprime_power_restriction_of_solution
#print axioms full_spectrum_six_two_iff_coprime_power
#print axioms descent_iff_coprime_power
end ATK.BealCoprimeExponentResidue
