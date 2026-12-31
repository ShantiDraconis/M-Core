import ATK.BealUnitEvenOutputConsumer20261231

namespace ATK.BealUnitEvenOutput
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision

/-- This tuple passed precisely the earlier parameter filters, including
full powered-modulus precision, but the new unconditional descent excludes it. -/
theorem strict_unit_even_output_example :
    (0<(1:ℕ) ∧ 0<(3:ℕ) ∧ 0<(7:ℕ) ∧ 2<(6:ℕ) ∧ 2<(3:ℕ) ∧ 2<(4:ℕ)) ∧
    (¬3∣Nat.gcd 6 (Nat.gcd 3 4) ∧ ¬4∣Nat.gcd 6 (Nat.gcd 3 4)) ∧
    (¬(4∣(6:ℕ) ∧ 4∣(3:ℕ) ∧ 2∣(4:ℕ)) ∧
     ¬(4∣(6:ℕ) ∧ 2∣(3:ℕ) ∧ 4∣(4:ℕ)) ∧
     ¬(2∣(6:ℕ) ∧ 4∣(3:ℕ) ∧ 4∣(4:ℕ))) ∧
    Nat.Coprime 1 3 ∧ Q4PrimeRestriction 1 3 6 3 4 ∧
    Q4CubicExactRestrictionFourthNonresidue 1 3 7 6 3 4 ∧
    Q4CubicEighthRestriction 1 3 7 6 3 4 ∧
    Q4CubicBothThirdRestriction 1 3 7 6 3 4 ∧
    Q4OddCubicRestriction 1 3 7 6 3 4 ∧
    Q4PrimeFiveRestriction 1 3 7 6 3 4 ∧
    Q4EvenLiftRestriction 1 3 7 6 3 4 ∧
    Q4UnifiedPrimeRestriction 1 3 7 6 3 4 ∧
    Q4CubicLiftSupportRestriction 1 3 7 6 3 4 ∧
    UnitBaseRestriction 1 3 7 6 3 4 ∧ RegularExponentRestriction 6 3 4 ∧
    Q4OddEvenEvenExclusion 1 3 7 6 3 4 ∧ OutputPrimeSpectrumRestriction 7 6 3 ∧
    AllPrimePowerRestriction 1 3 7 6 3 4 ∧ DyadicDifferenceRestriction 1 3 6 3 4 ∧
    SixSixTwoExclusion 6 3 4 ∧ PrecisionRestriction 1 3 7 6 3 4 ∧
    ¬UnitEvenOutputRestriction 1 3 4 := by
  have hpPow {p k n : ℕ} (hd : p^(k+1)∣n) : p∣n :=
    (dvd_pow (dvd_refl p) (by omega : k+1≠0)).trans hd
  have h4 : ∀ p k : ℕ, p.Prime → Odd p → ¬p^(k+1)∣(4:ℕ) := by
    intro p k hp ho hh
    have hp4 := hpPow hh
    have hp2 : p∣(2:ℕ) := hp.dvd_of_dvd_pow (n:=2) (by simpa using hp4)
    have heq : p=2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2).resolve_left hp.ne_one
    exact (by decide : ¬Odd (2:ℕ)) (heq ▸ ho)
  have hk6 : ∀ k : ℕ, 2^k∣(6:ℕ) → k≤1 := by
    intro k h
    by_contra hn
    have hh : 2^2∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬(4:ℕ)∣6) (by simpa using hh.trans h)
  have hk3 : ∀ k : ℕ, 2^k∣(3:ℕ) → k=0 := by
    intro k h
    by_contra hn
    have hh : 2^1∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬2∣(3:ℕ)) (by simpa using hh.trans h)
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_,by unfold SixSixTwoExclusion; decide,?_,?_⟩
  · intro p hp _
    constructor <;> intro h
    · exact False.elim ((by decide : ¬4∣(6:ℕ)) h.1)
    · exact False.elim ((by decide : ¬4∣(3:ℕ)) h.1)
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
  · intro p k hp hodd hx hy hp7
    have hp' : p=7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7).resolve_left hp.ne_one
    subst p
    have hk := hk3 k hy
    subst k
    decide
  · intro p k hp ho
    refine ⟨?_,?_,?_⟩ <;> intro h
    · exact False.elim (h4 p k hp ho h.2)
    · exact False.elim (h4 p k hp ho h.2)
    · have hp3 := hpPow h.2
      have hp' : p=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left hp.ne_one
      subst p
      have hk : k=0 := by
        by_contra hn
        have hh : 3^2∣3^(k+1) := pow_dvd_pow 3 (by omega)
        exact (by decide : ¬(9:ℕ)∣3) (by simpa using hh.trans h.2)
      subst k
      exact ⟨7,by decide,by decide,by decide,by decide⟩
  · intro K
    have hempty (a K : ℕ) (hK : K≤1) : DyadicSpectrum a K := by
      refine ⟨fun i => False.elim (by have hi := i.isLt; omega),?_,?_⟩
      · intro i j _; omega
      · intro i; have hi := i.isLt; omega
    exact ⟨fun h => hempty 1 K (by have := hk3 K h.1; omega),fun h => hempty 3 K (hk6 K h.1)⟩
  · intro M
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨hM,_⟩
      have hm : M=1 := Nat.dvd_one.mp (by simpa using hM)
      subst M
      exact ⟨1,isUnit_one,by decide,by decide⟩
    · intro h; exact False.elim ((by decide : ¬Nat.Coprime 6 4) h.2)
    · intro h; exact False.elim ((by decide : ¬Nat.Coprime 6 3) h.2.1)
    · intro h; exact False.elim ((by decide : ¬Nat.Coprime 6 3) h.2.1)
  · intro h
    exact ((h.1 ⟨rfl,by decide⟩).1) (by decide)

#print axioms strict_unit_even_output_example
end ATK.BealUnitEvenOutput
