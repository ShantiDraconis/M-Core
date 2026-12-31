import ATK.BealPrimePowerAllOrientations20261231

namespace ATK.BealPrimePowerChannel

/-- Every odd repeated prime power gives a full order channel in the
opposite base, in each of the three orientations. -/
def PrimePowerChannel (a p k : ℕ) : Prop :=
  ∃ l : ℕ, l.Prime ∧ l∣a ∧ p^(k+1)∣l-1 ∧ l≠p

def AllPrimePowerRestriction (a b c x y z : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p →
    ((p^(k+1)∣y ∧ p^(k+1)∣z) → PrimePowerChannel a p k) ∧
    ((p^(k+1)∣x ∧ p^(k+1)∣z) → PrimePowerChannel b p k) ∧
    ((p^(k+1)∣x ∧ p^(k+1)∣y) → PrimePowerChannel c p k)

theorem all_prime_power_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 0<x) (hy : 0<y) (hz : 2<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    AllPrimePowerRestriction a b c x y z := by
  intro p k hp hodd
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he' : a^x+(b^u)^(p^(k+1))=(c^v)^(p^(k+1)) := by
      rw [←pow_mul,←pow_mul,mul_comm u (p^(k+1)),mul_comm v (p^(k+1)),←hu,←hv]
      exact he
    exact difference_prime_power_support hp hodd hx ha (pow_pos hb _) (hab.pow_right u) he'
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he' : b^y+(a^u)^(p^(k+1))=(c^v)^(p^(k+1)) := by
      rw [←pow_mul,←pow_mul,mul_comm u (p^(k+1)),mul_comm v (p^(k+1)),←hu,←hv,add_comm]
      exact he
    exact difference_prime_power_support hp hodd hy hb (pow_pos ha _) (hab.symm.pow_right u) he'
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he' : (a^u)^(p^(k+1))+(b^v)^(p^(k+1))=c^z := by
      rw [←pow_mul,←pow_mul,mul_comm u (p^(k+1)),mul_comm v (p^(k+1)),←hu,←hv]
      exact he
    exact sum_prime_power_support hp hodd hz (pow_pos ha _) (pow_pos hb _) hc
      ((hab.pow_left u).pow_right v) he'

/-- Concrete entire subclass exclusion: no output with all prime divisors
outside the exact prime-power congruence channel can occur. -/
theorem no_sum_without_prime_power_channel {a b c p q k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 2<q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (hs : ∀ l : ℕ, l.Prime → l∣c → l≠p → ¬p^(k+1)∣l-1) :
    a^(p^(k+1))+b^(p^(k+1))≠c^q := by
  intro he
  obtain ⟨l,hl,hlc,hlm,hlp⟩ := sum_prime_power_support hp hodd hq ha hb hc hab he
  exact hs l hl hlc hlp hlm

#print axioms all_prime_power_restriction_of_solution
#print axioms no_sum_without_prime_power_channel
end ATK.BealPrimePowerChannel

namespace ATK.BealFermatDescent

def ExclusaoResidualDescidaPrimePower : Prop :=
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
    ATK.BealOddPrimeResidualConsumer.OddPrimeRestriction a b c x y z →
    ATK.BealOddPrimeSumChannel.SumPrimeRestriction c x y →
    ATK.BealPrimePowerChannel.AllPrimePowerRestriction a b c x y z → a^x+b^y ≠ c^z

theorem all_prime_orientations_iff_prime_power :
    ExclusaoResidualDescidaAllPrimeOrientations ↔ ExclusaoResidualDescidaPrimePower := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff hSum _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff hSum
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff hSum hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff hSum
      (ATK.BealPrimePowerChannel.all_prime_power_restriction_of_solution ha hb hc (by omega) (by omega) hz hab hEq) hEq

theorem descent_iff_prime_power : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaPrimePower :=
  descent_iff_all_prime_orientations.trans all_prime_orientations_iff_prime_power

#print axioms all_prime_orientations_iff_prime_power
#print axioms descent_iff_prime_power
end ATK.BealFermatDescent
