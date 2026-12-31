import ATK.BealAllPrimeOrientationResidual20261231

namespace ATK.BealFermatDescent
open ATK.BealOddPrimeResidualConsumer ATK.BealOddPrimeSumChannel

/-- A point in the previous parameter domain (not a claimed Diophantine
solution), now removed by the new sum-channel producer. -/
theorem strict_sum_prime_residual_example :
    (0<(2:ℕ) ∧ 0<(3:ℕ) ∧ 0<(5:ℕ) ∧ 2<(5:ℕ) ∧ 2<(7:ℕ)) ∧
    (¬3∣Nat.gcd 5 (Nat.gcd 5 7) ∧ ¬4∣Nat.gcd 5 (Nat.gcd 5 7)) ∧
    (¬(4∣(5:ℕ) ∧ 4∣(5:ℕ) ∧ 2∣(7:ℕ)) ∧
     ¬(4∣(5:ℕ) ∧ 2∣(5:ℕ) ∧ 4∣(7:ℕ)) ∧
     ¬(2∣(5:ℕ) ∧ 4∣(5:ℕ) ∧ 4∣(7:ℕ))) ∧
    Nat.Coprime 2 3 ∧ Q4PrimeRestriction 2 3 5 5 7 ∧
    Q4CubicExactRestrictionFourthNonresidue 2 3 5 5 5 7 ∧
    Q4CubicEighthRestriction 2 3 5 5 5 7 ∧
    Q4CubicBothThirdRestriction 2 3 5 5 5 7 ∧
    Q4OddCubicRestriction 2 3 5 5 5 7 ∧
    Q4PrimeFiveRestriction 2 3 5 5 5 7 ∧
    Q4EvenLiftRestriction 2 3 5 5 5 7 ∧
    Q4UnifiedPrimeRestriction 2 3 5 5 5 7 ∧
    Q4CubicLiftSupportRestriction 2 3 5 5 5 7 ∧
    UnitBaseRestriction 2 3 5 5 5 7 ∧ RegularExponentRestriction 5 5 7 ∧
    Q4OddEvenEvenExclusion 2 3 5 5 5 7 ∧ OutputPrimeSpectrumRestriction 5 5 5 ∧
    OddPrimeRestriction 2 3 5 5 5 7 ∧ ¬SumPrimeRestriction 5 5 5 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_⟩
  · intro p _ _
    constructor <;> intro h
    all_goals exact False.elim ((by decide : ¬4∣(5:ℕ)) h.1)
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
    have hp' : p=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5).resolve_left hp.ne_one
    subst p
    have hk : k=0 := by
      by_contra hn
      have h2 : 2^1∣2^k := pow_dvd_pow 2 (by omega)
      exact (by decide : ¬2∣(5:ℕ)) (by simpa using h2.trans hx)
    subst k
    decide
  · intro p hp _
    constructor <;> rintro ⟨h5,h7⟩
    all_goals exact False.elim (hp.not_dvd_one (Nat.dvd_gcd h5 h7))
  · intro h
    obtain ⟨l,hl,hl5,_,hlp⟩ := h 5 (by decide) (by decide) (by decide) (by decide)
    exact hlp (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hl5).resolve_left hl.ne_one)

#print axioms strict_sum_prime_residual_example
end ATK.BealFermatDescent
