import ATK.BealParityOriginalConsumer20261231

namespace ATK.BealTriadic
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity

/-- Exact power residue modulo nine, preserving the exponent's period-six tail. -/
def triadicResidue (a k : ℕ) : ℕ :=
  if a%3=0 then 0 else ((a%9)^(k%6))%9

theorem unit_sixth_mod_nine (a : ℕ) (ha : a%3≠0) : a^6%9=1 := by
  rw [Nat.pow_mod]
  have hm : (a%9)%3≠0 := by rwa [Nat.mod_mod_of_dvd a (by decide : 3∣9)]
  have h : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h]

theorem power_mod_nine_exact (a k : ℕ) (hk : 2≤k) :
    a^k%9=triadicResidue a k := by
  unfold triadicResidue
  split
  · rename_i ha
    have hd : 3∣a := Nat.dvd_iff_mod_eq_zero.mpr ha
    exact Nat.dvd_iff_mod_eq_zero.mp
      (show 9∣a^k from pow_dvd_pow_of_dvd_of_le hd hk)
  · rename_i ha
    have he (m : ℕ) : a^(6*m)%9=1 := by
      rw [pow_mul,Nat.pow_mod,unit_sixth_mod_nine a ha]
      simp
    calc
      a^k%9 = a^(6*(k/6)+k%6)%9 := by exact congrArg (fun e : ℕ => a^e%9) (by omega)
      _ = ((a%9)^(k%6))%9 := by
        rw [pow_add,Nat.mul_mod,he,Nat.pow_mod a (k%6) 9]
        simp

def TriadicRestriction (a b c x y z : ℕ) : Prop :=
  triadicResidue c z = (triadicResidue a x + triadicResidue b y)%9

theorem triadic_restriction_of_solution {a b c x y z : ℕ}
    (hx : 2≤x) (hy : 2≤y) (hz : 2≤z)
    (he : a^x+b^y=c^z) : TriadicRestriction a b c x y z := by
  have h := congrArg (fun n : ℕ => n%9) he
  rw [Nat.add_mod,power_mod_nine_exact a x hx,power_mod_nine_exact b y hy,
    power_mod_nine_exact c z hz] at h
  exact h.symm

def ExclusaoResidualDescidaTriadic : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → a^x+b^y ≠ c^z



theorem parity_iff_triadic :
    ExclusaoResidualDescidaParity ↔ ExclusaoResidualDescidaTriadic := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity
      (triadic_restriction_of_solution (by omega) (by omega) (by omega) hEq) hEq

theorem descent_iff_triadic : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaTriadic :=
  ATK.BealParity.descent_iff_parity.trans parity_iff_triadic

/-- Exact original Beal conjecture consumer, with the same proposition as `Beal.fecha`. -/
theorem beal_iff_triadic : ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualDescidaTriadic :=
  ATK.BealFermatDescent.beal_iff_residual_descida.trans descent_iff_triadic

theorem beal_original_of_triadic (h : ExclusaoResidualDescidaTriadic) :
    ATK.Conditional.Beal.BealConjecture := beal_iff_triadic.mpr h


#print axioms power_mod_nine_exact
#print axioms triadic_restriction_of_solution
#print axioms parity_iff_triadic
#print axioms descent_iff_triadic
#print axioms beal_iff_triadic
#print axioms beal_original_of_triadic
end ATK.BealTriadic

