import ATK.BealCoprimeExponentModulus20261231

namespace ATK.BealCoprimeExponentPrecision
open ATK.BealFermatDescent ATK.BealReduction
open ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentResidue ATK.BealCoprimeExponentModulus

/-- All exact powered-base divisors, preserving units and all orientations. -/
def PrecisionRestriction (a b c x y z : ℕ) : Prop :=
  ∀ M : ℕ,
    ((M∣a^x ∧ y.Coprime z) → ∃ t : ZMod M, IsUnit t ∧ (b : ZMod M)=t^z ∧ (c : ZMod M)=t^y) ∧
    ((M∣b^y ∧ x.Coprime z) → ∃ t : ZMod M, IsUnit t ∧ (a : ZMod M)=t^z ∧ (c : ZMod M)=t^x) ∧
    ((M∣c^z ∧ x.Coprime y ∧ Odd x) → ∃ t : ZMod M, IsUnit t ∧ -(a : ZMod M)=t^y ∧ (b : ZMod M)=t^x) ∧
    ((M∣c^z ∧ x.Coprime y ∧ Odd y) → ∃ t : ZMod M, IsUnit t ∧ (a : ZMod M)=t^y ∧ -(b : ZMod M)=t^x)

theorem precision_restriction_of_solution {a b c x y z : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    PrecisionRestriction a b c x y z := by
  intro M
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨hM,hcop⟩
    exact difference_modulus_common_root hx hy hz hab hcop hM he
  · rintro ⟨hM,hcop⟩
    exact difference_modulus_common_root hy hx hz hab.symm hcop hM (by simpa [add_comm] using he)
  all_goals
    rintro ⟨hM,hcop,hodd⟩
    have hac := coprime_ac_de_ab hx hz he hab
    have hbc := coprime_bc_de_ab hy hz he hab
    have haM : a.Coprime M := (hac.pow_right z).of_dvd_right hM
    have hbM : b.Coprime M := (hbc.pow_right z).of_dvd_right hM
    have hau : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr haM
    have hbu : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr hbM
    have hE : (a : ZMod M)^x+(b : ZMod M)^y=(c : ZMod M)^z := by
      simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod M)) he
    have hZ : (c : ZMod M)^z=0 := by
      rw [←Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hM
    rw [hZ] at hE
  · have hneg : (-(a : ZMod M))^x=(b : ZMod M)^y := by
      rw [hodd.neg_pow]; linear_combination -hE
    exact unit_common_root hx hy hcop hau.neg hbu hneg
  · have hneg : (a : ZMod M)^x=(-(b : ZMod M))^y := by
      rw [hodd.neg_pow]; linear_combination hE
    exact unit_common_root hx hy hcop hau hbu.neg hneg

def ExclusaoResidualDescidaCoprimePrecision : Prop :=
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
    SixSixTwoExclusion x y z → CoprimePowerRestriction a b c x y z → PrecisionRestriction a b c x y z → a^x+b^y ≠ c^z

theorem coprime_power_iff_precision :
    ExclusaoResidualDescidaCoprimePower ↔ ExclusaoResidualDescidaCoprimePrecision := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hP _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hP
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hP hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hP
      (precision_restriction_of_solution (by omega) (by omega) (by omega) hab hEq) hEq

theorem descent_iff_coprime_precision :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaCoprimePrecision :=
  descent_iff_coprime_power.trans coprime_power_iff_precision

#print axioms precision_restriction_of_solution
#print axioms coprime_power_iff_precision
#print axioms descent_iff_coprime_precision
end ATK.BealCoprimeExponentPrecision
