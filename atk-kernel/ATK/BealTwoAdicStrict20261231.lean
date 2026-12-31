import ATK.BealTwoAdicResidual20261231

namespace ATK.BealFermatDescent
open ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference

/-- A strict parameter-domain reduction: 17 itself satisfies both dyadic
congruence channels, but cannot supply two distinct prime divisors.
This tuple is not a Diophantine solution. -/
theorem strict_dyadic_residual_example :
    (0<(17:ℕ) ∧ 0<(2:ℕ) ∧ 0<(3:ℕ) ∧ 2<(3:ℕ) ∧ 2<(8:ℕ)) ∧
    (¬3∣Nat.gcd 3 (Nat.gcd 8 8) ∧ ¬4∣Nat.gcd 3 (Nat.gcd 8 8)) ∧
    (¬(4∣(3:ℕ) ∧ 4∣(8:ℕ) ∧ 2∣(8:ℕ)) ∧
     ¬(4∣(3:ℕ) ∧ 2∣(8:ℕ) ∧ 4∣(8:ℕ)) ∧
     ¬(2∣(3:ℕ) ∧ 4∣(8:ℕ) ∧ 4∣(8:ℕ))) ∧
    Nat.Coprime 17 2 ∧ Q4PrimeRestriction 17 2 3 8 8 ∧
    Q4CubicExactRestrictionFourthNonresidue 17 2 3 3 8 8 ∧
    Q4CubicEighthRestriction 17 2 3 3 8 8 ∧
    Q4CubicBothThirdRestriction 17 2 3 3 8 8 ∧
    Q4OddCubicRestriction 17 2 3 3 8 8 ∧
    Q4PrimeFiveRestriction 17 2 3 3 8 8 ∧
    Q4EvenLiftRestriction 17 2 3 3 8 8 ∧
    Q4UnifiedPrimeRestriction 17 2 3 3 8 8 ∧
    Q4CubicLiftSupportRestriction 17 2 3 3 8 8 ∧
    UnitBaseRestriction 17 2 3 3 8 8 ∧ RegularExponentRestriction 3 8 8 ∧
    Q4OddEvenEvenExclusion 17 2 3 3 8 8 ∧ OutputPrimeSpectrumRestriction 3 3 8 ∧
    AllPrimePowerRestriction 17 2 3 3 8 8 ∧ ¬DyadicDifferenceRestriction 17 2 3 8 8 := by
  have h8 : ∀ p k : ℕ, p.Prime → Odd p → ¬p^(k+1)∣(8:ℕ) := by
    intro p k hp ho hd
    have hp8 : p∣(8:ℕ) := (dvd_pow (dvd_refl p) (by omega : k+1≠0)).trans hd
    have hp2 : p∣(2:ℕ) := hp.dvd_of_dvd_pow (n:=3) (by simpa using hp8)
    have heq : p=2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2).resolve_left hp.ne_one
    exact (by decide : ¬Odd (2:ℕ)) (heq ▸ ho)
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_⟩
  · intro p hp _
    constructor
    · intro h
      exact False.elim ((by decide : ¬4∣(3:ℕ)) h.1)
    · intro h
      exact False.elim (hp.not_dvd_one (Nat.dvd_gcd h.2.1 h.2.2.1))
  · intro u v w hu
    constructor <;> intro h <;> omega
  · intro u v w hu
    constructor <;> intro h <;> omega
  · intro u v w hu
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw hve hwe
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · refine ⟨by decide,?_⟩
    intro p hp _ _ h
    exact hp.not_dvd_one h
  · intro u v w hu hv hw hve hwe
    constructor <;> intro h <;> omega
  · intro p k hp hodd hx hy hp3
    have hp' : p=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left hp.ne_one
    subst p
    have hk : k=0 := by
      by_contra hn
      have h2 : 2^1∣2^k := pow_dvd_pow 2 (by omega)
      exact (by decide : ¬2∣(3:ℕ)) (by simpa using h2.trans hx)
    subst k
    decide
  · intro p k hp ho
    refine ⟨?_,?_,?_⟩ <;> intro h
    · exact False.elim (h8 p k hp ho h.1)
    · exact False.elim (h8 p k hp ho h.2)
    · exact False.elim (h8 p k hp ho h.2)
  · intro h
    have hh := (h 3).1 ⟨by decide,by decide⟩
    exact not_dyadic_spectrum_prime_power (p:=17) (s:=1) (K:=3) (by decide) (by decide) (by simpa using hh)

#print axioms strict_dyadic_residual_example
end ATK.BealFermatDescent
