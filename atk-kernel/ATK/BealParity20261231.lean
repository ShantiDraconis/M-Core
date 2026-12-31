import ATK.BealUnitEvenOutputConsumer20261231

namespace ATK.BealParity
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput

theorem pow_mod_two_exact (n k : ℕ) (hk : 0<k) : n^k % 2 = n % 2 := by
  rw [Nat.pow_mod]
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h|h <;> simp [h, hk.ne']

/-- All odd squares have exact dyadic residue 1 modulo 8. -/
theorem odd_square_mod_eight (n : ℕ) (hn : n%2=1) : n^2%8=1 := by
  rw [Nat.pow_mod]
  have hm : (n%8)%2=1 := by rw [Nat.mod_mod_of_dvd n (by decide : 2∣8)]; exact hn
  have h : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rcases h with h|h|h|h <;> rw [h]

def dyadicResidue (a k : ℕ) : ℕ :=
  if a%2=0 then 0 else if k%2=0 then 1 else a%8

theorem power_mod_eight_exact (a k : ℕ) (hk : 3≤k) :
    a^k%8=dyadicResidue a k := by
  unfold dyadicResidue
  split
  · rename_i ha
    have hd : 2∣a := Nat.dvd_iff_mod_eq_zero.mpr ha
    exact Nat.dvd_iff_mod_eq_zero.mp
      (show 8∣a^k from pow_dvd_pow_of_dvd_of_le hd hk)
  · rename_i ha
    have ha1 : a%2=1 := by omega
    have he (m : ℕ) : a^(2*m)%8=1 := by
      rw [pow_mul,Nat.pow_mod,odd_square_mod_eight a ha1]
      simp
    split
    · rename_i h
      rw [show k=2*(k/2) by omega]
      exact he _
    · rename_i h
      rw [show k=2*(k/2)+1 by omega,pow_succ,Nat.mul_mod,he]
      simp

/-- Exact parity and residue modulo 8 in all exponent signatures k≥3. -/
def ParityRestriction (a b c x y z : ℕ) : Prop :=
  c%2 = (a%2+b%2)%2 ∧
  dyadicResidue c z = (dyadicResidue a x + dyadicResidue b y)%8

theorem parity_restriction_of_solution {a b c x y z : ℕ}
    (hx : 3≤x) (hy : 3≤y) (hz : 3≤z)
    (he : a^x+b^y=c^z) : ParityRestriction a b c x y z := by
  constructor
  · have h := congrArg (fun n : ℕ => n%2) he
    rw [Nat.add_mod, pow_mod_two_exact a x (by omega),
      pow_mod_two_exact b y (by omega), pow_mod_two_exact c z (by omega)] at h
    exact h.symm
  · have h := congrArg (fun n : ℕ => n%8) he
    rw [Nat.add_mod,power_mod_eight_exact a x hx,power_mod_eight_exact b y hy,
      power_mod_eight_exact c z hz] at h
    exact h.symm

def ExclusaoResidualDescidaParity : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → a^x+b^y ≠ c^z



theorem unit_even_output_iff_parity :
    ExclusaoResidualDescidaUnitEvenOutput ↔ ExclusaoResidualDescidaParity := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit
      (parity_restriction_of_solution (by omega) (by omega) (by omega) hEq) hEq

theorem descent_iff_parity : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaParity :=
  descent_iff_unit_even_output.trans unit_even_output_iff_parity

/-- Exact original Beal conjecture consumer, with the same proposition as `Beal.fecha`. -/
theorem beal_iff_parity : ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualDescidaParity :=
  ATK.BealFermatDescent.beal_iff_residual_descida.trans descent_iff_parity

theorem beal_original_of_parity (h : ExclusaoResidualDescidaParity) :
    ATK.Conditional.Beal.BealConjecture := beal_iff_parity.mpr h

#print axioms beal_iff_parity
#print axioms beal_original_of_parity
#print axioms pow_mod_two_exact
#print axioms odd_square_mod_eight
#print axioms power_mod_eight_exact
#print axioms parity_restriction_of_solution
#print axioms unit_even_output_iff_parity
#print axioms descent_iff_parity
end ATK.BealParity

