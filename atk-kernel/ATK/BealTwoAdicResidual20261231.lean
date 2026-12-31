import ATK.BealTwoAdicDifference20261231

namespace ATK.BealTwoAdicDifference
open ATK.BealPrimePowerChannel ATK.BealOddPrimeResidualConsumer ATK.BealOddPrimeSumChannel

def DyadicSpectrum (a K : ℕ) : Prop :=
  ∃ f : Fin (K-1) → ℕ, Function.Injective f ∧
    ∀ i, (f i).Prime ∧ 2<f i ∧ f i∣a ∧ 2^(i.val+2)∣f i-1

theorem dyadic_spectrum_of_difference {a b c q K : ℕ}
    (ha : 0<a) (hb : 0<b) (hq : 0<q) (hcop : a.Coprime b)
    (he : a^q+b^(2^K)=c^(2^K)) : DyadicSpectrum a K := by
  obtain ⟨f,hf,h⟩ := difference_dyadic_injection ha hb hq hcop he
  exact ⟨f,hf,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.2⟩⟩

/-- The isolated base cannot be a single prime power if there are at least
two distinct dyadic layers. Positivity of s need not be assumed. -/
theorem not_dyadic_spectrum_prime_power {p s K : ℕ} (hp : p.Prime) (hK : 3≤K) :
    ¬DyadicSpectrum (p^s) K := by
  rintro ⟨f,hf,h⟩
  let i : Fin (K-1) := ⟨0,by omega⟩
  let j : Fin (K-1) := ⟨1,by omega⟩
  have hi : f i=p := ((Nat.dvd_prime hp).mp ((h i).1.dvd_of_dvd_pow (h i).2.2.1)).resolve_left (h i).1.ne_one
  have hj : f j=p := ((Nat.dvd_prime hp).mp ((h j).1.dvd_of_dvd_pow (h j).2.2.1)).resolve_left (h j).1.ne_one
  have hEq := congrArg Fin.val (hf (hi.trans hj.symm))
  exact (by decide : (0:ℕ)≠1) hEq

/-- Direct unconditional exclusion for every pair of exponents with the
common factor eight, when the opposite base has only a single prime. -/
theorem difference_prime_power_base_excluded {p s b c q y z : ℕ}
    (hp : p.Prime) (hb : 0<b) (hq : 0<q) (hcop : (p^s).Coprime b)
    (hy : 8∣y) (hz : 8∣z) :
    (p^s)^q+b^y≠c^z := by
  intro he
  obtain ⟨u,hu⟩ := hy
  obtain ⟨v,hv⟩ := hz
  have he' : (p^s)^q+(b^u)^(2^3)=(c^v)^(2^3) := by
    have hb' : (b^u)^(2^3)=b^y := by rw [←pow_mul,mul_comm u (2^3)]; exact congrArg (fun n : ℕ => b^n) hu.symm
    have hc' : (c^v)^(2^3)=c^z := by rw [←pow_mul,mul_comm v (2^3)]; exact congrArg (fun n : ℕ => c^n) hv.symm
    rwa [hb',hc']
  exact not_dyadic_spectrum_prime_power hp (by decide : 3≤3)
    (dyadic_spectrum_of_difference (pow_pos hp.pos _) (pow_pos hb _) hq (hcop.pow_right _) he')

def DyadicDifferenceRestriction (a b x y z : ℕ) : Prop :=
  ∀ K : ℕ, ((2^K∣y ∧ 2^K∣z) → DyadicSpectrum a K) ∧
    ((2^K∣x ∧ 2^K∣z) → DyadicSpectrum b K)

theorem dyadic_difference_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : DyadicDifferenceRestriction a b x y z := by
  intro K
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he' : a^x+(b^u)^(2^K)=(c^v)^(2^K) := by
      rw [←pow_mul,←pow_mul,mul_comm u (2^K),mul_comm v (2^K),←hu,←hv]
      exact he
    exact dyadic_spectrum_of_difference ha (pow_pos hb _) hx (hab.pow_right _) he'
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he' : b^y+(a^u)^(2^K)=(c^v)^(2^K) := by
      rw [←pow_mul,←pow_mul,mul_comm u (2^K),mul_comm v (2^K),←hu,←hv,add_comm]
      exact he
    exact dyadic_spectrum_of_difference hb (pow_pos ha _) hy (hab.symm.pow_right _) he'

/-- The full prime-power restriction subsumes both old prime-only
restrictions at k=0. This eliminates two independent hypothesis fields. -/
theorem full_prime_power_implies_prime_only {a b c x y z : ℕ}
    (h : AllPrimePowerRestriction a b c x y z) :
    OddPrimeRestriction a b c x y z ∧ SumPrimeRestriction c x y := by
  constructor
  · intro p hp hodd
    have h0 := h p 0 hp hodd
    simpa [PrimePowerChannel, PrimeChannel] using And.intro h0.1 h0.2.1
  · intro p hp hodd hx hy
    have h0 := (h p 0 hp hodd).2.2
    have hh := h0 (by simpa using And.intro hx hy)
    simpa [PrimePowerChannel, PrimeChannel] using hh

#print axioms dyadic_spectrum_of_difference
#print axioms not_dyadic_spectrum_prime_power
#print axioms difference_prime_power_base_excluded
#print axioms dyadic_difference_restriction_of_solution
#print axioms full_prime_power_implies_prime_only
end ATK.BealTwoAdicDifference

namespace ATK.BealFermatDescent

def ExclusaoResidualDescidaFullSpectrum : Prop :=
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
    ATK.BealPrimePowerChannel.AllPrimePowerRestriction a b c x y z →
    ATK.BealTwoAdicDifference.DyadicDifferenceRestriction a b x y z → a^x+b^y ≠ c^z

theorem prime_power_iff_full_spectrum :
    ExclusaoResidualDescidaPrimePower ↔ ExclusaoResidualDescidaFullSpectrum := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPower _
    obtain ⟨hDiff,hSum⟩ := ATK.BealTwoAdicDifference.full_prime_power_implies_prime_only hPower
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hDiff hSum hPower
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut _ _ hPower hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPower
      (ATK.BealTwoAdicDifference.dyadic_difference_restriction_of_solution ha hb (by omega) (by omega) hab hEq) hEq

theorem descent_iff_full_spectrum : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaFullSpectrum :=
  descent_iff_prime_power.trans prime_power_iff_full_spectrum

#print axioms prime_power_iff_full_spectrum
#print axioms descent_iff_full_spectrum
end ATK.BealFermatDescent
