import ATK.BealPowerGapOriginalConsumer20261231

namespace ATK.BealPowerGapBounds
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic

/-- A tuple satisfying every preceding filter and scalar parity balance,
dyadic and triadic balance, but below the exact common-order power gap. -/
theorem strict_power_gap_example :
    (0<(43:ℕ) ∧ 0<(198:ℕ) ∧ 0<(163:ℕ) ∧ 2<(15:ℕ) ∧ 2<(21:ℕ) ∧ 2<(35:ℕ)) ∧
    (¬3∣Nat.gcd 15 (Nat.gcd 21 35) ∧ ¬4∣Nat.gcd 15 (Nat.gcd 21 35)) ∧
    (¬(4∣(15:ℕ) ∧ 4∣(21:ℕ) ∧ 2∣(35:ℕ)) ∧
     ¬(4∣(15:ℕ) ∧ 2∣(21:ℕ) ∧ 4∣(35:ℕ)) ∧
     ¬(2∣(15:ℕ) ∧ 4∣(21:ℕ) ∧ 4∣(35:ℕ))) ∧
    Nat.Coprime 43 198 ∧ Q4PrimeRestriction 43 198 15 21 35 ∧
    Q4CubicExactRestrictionFourthNonresidue 43 198 163 15 21 35 ∧
    Q4CubicEighthRestriction 43 198 163 15 21 35 ∧
    Q4CubicBothThirdRestriction 43 198 163 15 21 35 ∧
    Q4OddCubicRestriction 43 198 163 15 21 35 ∧
    Q4PrimeFiveRestriction 43 198 163 15 21 35 ∧
    Q4EvenLiftRestriction 43 198 163 15 21 35 ∧
    Q4UnifiedPrimeRestriction 43 198 163 15 21 35 ∧
    Q4CubicLiftSupportRestriction 43 198 163 15 21 35 ∧
    UnitBaseRestriction 43 198 163 15 21 35 ∧ RegularExponentRestriction 15 21 35 ∧
    Q4OddEvenEvenExclusion 43 198 163 15 21 35 ∧ OutputPrimeSpectrumRestriction 163 15 21 ∧
    AllPrimePowerRestriction 43 198 163 15 21 35 ∧ DyadicDifferenceRestriction 43 198 15 21 35 ∧
    SixSixTwoExclusion 15 21 35 ∧ PrecisionRestriction 43 198 163 15 21 35 ∧
    UnitEvenOutputRestriction 43 198 35 ∧
    ParityRestriction 43 198 163 15 21 35 ∧ TriadicRestriction 43 198 163 15 21 35 ∧ ¬CommonOrderGapRestriction 43 198 163 15 21 35 := by
  have hpPow {p k n : ℕ} (hd : p^(k+1)∣n) : p∣n :=
    (dvd_pow (dvd_refl p) (by omega : k+1≠0)).trans hd
  have hk35 : ∀ k : ℕ, 2^k∣(35:ℕ) → k=0 := by
    intro k h
    by_contra hn
    have hh : 2^1∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬2∣(35:ℕ)) (by simpa using hh.trans h)
  have hk15 : ∀ k : ℕ, 2^k∣(15:ℕ) → k=0 := by
    intro k h
    by_contra hn
    have hh : 2^1∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬2∣(15:ℕ)) (by simpa using hh.trans h)
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_,by unfold SixSixTwoExclusion; decide,?_,?_,by unfold ParityRestriction dyadicResidue; decide,?_,?_⟩
  · intro p hp _
    constructor <;> intro h
    · exact False.elim ((by decide : ¬4∣(15:ℕ)) h.1)
    · exact False.elim ((by decide : ¬4∣(21:ℕ)) h.1)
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
  · intro p k hp hodd hx hy hp163
    have hp' : p=163 := ((Nat.dvd_prime (by decide : Nat.Prime 163)).mp hp163).resolve_left hp.ne_one
    subst p
    have hk := hk15 k hx
    subst k
    decide
  · intro p k hp ho
    refine ⟨?_,?_,?_⟩ <;> intro h
    · have hg : p∣(7:ℕ) := Nat.dvd_gcd (hpPow h.1) (hpPow h.2)
      have hp' : p=7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hg).resolve_left hp.ne_one
      subst p
      have hk : k=0 := by
        by_contra hn
        have hh : 7^2∣7^(k+1) := pow_dvd_pow 7 (by omega)
        exact (by decide : ¬(49:ℕ)∣21) (by simpa using hh.trans h.1)
      subst k
      exact ⟨43,by decide,by decide,by decide,by decide⟩
    · have hg : p∣(5:ℕ) := Nat.dvd_gcd (hpPow h.1) (hpPow h.2)
      have hp' : p=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hg).resolve_left hp.ne_one
      subst p
      have hk : k=0 := by
        by_contra hn
        have hh : 5^2∣5^(k+1) := pow_dvd_pow 5 (by omega)
        exact (by decide : ¬(25:ℕ)∣15) (by simpa using hh.trans h.1)
      subst k
      exact ⟨11,by decide,by decide,by decide,by decide⟩
    · have hg : p∣(3:ℕ) := Nat.dvd_gcd (hpPow h.1) (hpPow h.2)
      have hp' : p=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hg).resolve_left hp.ne_one
      subst p
      have hk : k=0 := by
        by_contra hn
        have hh : 3^2∣3^(k+1) := pow_dvd_pow 3 (by omega)
        exact (by decide : ¬(9:ℕ)∣15) (by simpa using hh.trans h.1)
      subst k
      exact ⟨163,by decide,by decide,by decide,by decide⟩
  · intro K
    have hempty (a K : ℕ) (hK : K=0) : DyadicSpectrum a K := by
      refine ⟨fun i => False.elim (by have hi := i.isLt; omega),?_,?_⟩
      · intro i j _; omega
      · intro i; have hi := i.isLt; omega
    exact ⟨fun h => hempty 43 K (hk35 K h.2),fun h => hempty 198 K (hk35 K h.2)⟩
  · intro M
    refine ⟨?_,?_,?_,?_⟩ <;> intro h
    · exact False.elim ((by decide : ¬Nat.Coprime 21 35) h.2)
    · exact False.elim ((by decide : ¬Nat.Coprime 15 35) h.2)
    · exact False.elim ((by decide : ¬Nat.Coprime 15 21) h.2.1)
    · exact False.elim ((by decide : ¬Nat.Coprime 15 21) h.2.1)
  · unfold UnitEvenOutputRestriction
    constructor <;> intro h <;> omega
  · unfold TriadicRestriction triadicResidue
    decide
  · intro h
    have hh := h.1 3 5 6 (by decide) (by decide)
    norm_num at hh

#print axioms strict_power_gap_example
end ATK.BealPowerGapBounds


