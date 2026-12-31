import ATK.BealPrimePowerResidual20261231

namespace ATK.BealFermatDescent
open ATK.BealOddPrimeResidualConsumer ATK.BealOddPrimeSumChannel ATK.BealPrimePowerChannel

/-- A point in the previous parameter domain (not a claimed Diophantine
solution), now removed by the new sum-channel producer. -/
theorem strict_prime_power_residual_example :
    (0<(2:ℕ) ∧ 0<(3:ℕ) ∧ 0<(7:ℕ) ∧ 2<(9:ℕ) ∧ 2<(5:ℕ)) ∧
    (¬3∣Nat.gcd 9 (Nat.gcd 9 5) ∧ ¬4∣Nat.gcd 9 (Nat.gcd 9 5)) ∧
    (¬(4∣(9:ℕ) ∧ 4∣(9:ℕ) ∧ 2∣(5:ℕ)) ∧
     ¬(4∣(9:ℕ) ∧ 2∣(9:ℕ) ∧ 4∣(5:ℕ)) ∧
     ¬(2∣(9:ℕ) ∧ 4∣(9:ℕ) ∧ 4∣(5:ℕ))) ∧
    Nat.Coprime 2 3 ∧ Q4PrimeRestriction 2 3 9 9 5 ∧
    Q4CubicExactRestrictionFourthNonresidue 2 3 7 9 9 5 ∧
    Q4CubicEighthRestriction 2 3 7 9 9 5 ∧
    Q4CubicBothThirdRestriction 2 3 7 9 9 5 ∧
    Q4OddCubicRestriction 2 3 7 9 9 5 ∧
    Q4PrimeFiveRestriction 2 3 7 9 9 5 ∧
    Q4EvenLiftRestriction 2 3 7 9 9 5 ∧
    Q4UnifiedPrimeRestriction 2 3 7 9 9 5 ∧
    Q4CubicLiftSupportRestriction 2 3 7 9 9 5 ∧
    UnitBaseRestriction 2 3 7 9 9 5 ∧ RegularExponentRestriction 9 9 5 ∧
    Q4OddEvenEvenExclusion 2 3 7 9 9 5 ∧ OutputPrimeSpectrumRestriction 7 9 9 ∧
    OddPrimeRestriction 2 3 7 9 9 5 ∧ SumPrimeRestriction 7 9 9 ∧ ¬AllPrimePowerRestriction 2 3 7 9 9 5 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_,?_⟩
  · intro p _ _
    constructor <;> intro h
    all_goals exact False.elim ((by decide : ¬4∣(9:ℕ)) h.1)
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
  · intro p k hp hodd hx hy hp5
    have hp' : p=7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp5).resolve_left hp.ne_one
    subst p
    have hk : k=0 := by
      by_contra hn
      have h2 : 2^1∣2^k := pow_dvd_pow 2 (by omega)
      exact (by decide : ¬2∣(9:ℕ)) (by simpa using h2.trans hx)
    subst k
    decide
  · intro p hp _
    constructor <;> rintro ⟨h5,h7⟩
    all_goals exact False.elim (hp.not_dvd_one (Nat.dvd_gcd h5 h7))
  · intro p hp _ h9 _
    have hp3 : p∣3 := hp.dvd_of_dvd_pow (n:=2) (by simpa using h9)
    have hp' : p=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left hp.ne_one
    subst p
    exact ⟨7,by decide,by decide,by decide,by decide⟩
  · intro h
    obtain ⟨l,hl,hl7,hlm,_⟩ := (h 3 1 (by decide) (by decide)).2.2 ⟨by decide,by decide⟩
    have hl' : l=7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hl7).resolve_left hl.ne_one
    subst l
    exact (by decide : ¬3^(1+1)∣(7:ℕ)-1) hlm

#print axioms strict_prime_power_residual_example
end ATK.BealFermatDescent
