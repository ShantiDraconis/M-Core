import ATK.BealCoprimeExponentResidue20261231
namespace ATK.BealCoprimeExponentResidue
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference

/-- All-distinct prime-exponent parameter tuple; not a Diophantine solution.
It witnesses strictness relative to the entire preceding input domain. -/
theorem strict_coprime_power_example :
    (0<(11:ℕ) ∧ 0<(2:ℕ) ∧ 0<(3:ℕ) ∧ 2<(3:ℕ) ∧ 2<(5:ℕ) ∧ 2<(7:ℕ)) ∧
    (¬3∣Nat.gcd 3 (Nat.gcd 5 7) ∧ ¬4∣Nat.gcd 3 (Nat.gcd 5 7)) ∧
    (¬(4∣(3:ℕ) ∧ 4∣(5:ℕ) ∧ 2∣(7:ℕ)) ∧
     ¬(4∣(3:ℕ) ∧ 2∣(5:ℕ) ∧ 4∣(7:ℕ)) ∧
     ¬(2∣(3:ℕ) ∧ 4∣(5:ℕ) ∧ 4∣(7:ℕ))) ∧
    Nat.Coprime 11 2 ∧ Q4PrimeRestriction 11 2 3 5 7 ∧
    Q4CubicExactRestrictionFourthNonresidue 11 2 3 3 5 7 ∧
    Q4CubicEighthRestriction 11 2 3 3 5 7 ∧
    Q4CubicBothThirdRestriction 11 2 3 3 5 7 ∧
    Q4OddCubicRestriction 11 2 3 3 5 7 ∧
    Q4PrimeFiveRestriction 11 2 3 3 5 7 ∧
    Q4EvenLiftRestriction 11 2 3 3 5 7 ∧
    Q4UnifiedPrimeRestriction 11 2 3 3 5 7 ∧
    Q4CubicLiftSupportRestriction 11 2 3 3 5 7 ∧
    UnitBaseRestriction 11 2 3 3 5 7 ∧ RegularExponentRestriction 3 5 7 ∧
    Q4OddEvenEvenExclusion 11 2 3 3 5 7 ∧ OutputPrimeSpectrumRestriction 3 3 5 ∧
    AllPrimePowerRestriction 11 2 3 3 5 7 ∧ DyadicDifferenceRestriction 11 2 3 5 7 ∧
    SixSixTwoExclusion 3 5 7 ∧ ¬CoprimePowerRestriction 11 2 3 3 5 7 := by
  have hpPow {p k n : ℕ} (hd : p^(k+1)∣n) : p∣n :=
    (dvd_pow (dvd_refl p) (by omega : k+1≠0)).trans hd
  have hk3 : ∀ k : ℕ, 2^k∣(3:ℕ) → k=0 := by
    intro k h
    by_contra hn
    have hh : 2^1∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬2∣(3:ℕ)) (by simpa using hh.trans h)
  have hk5 : ∀ k : ℕ, 2^k∣(5:ℕ) → k=0 := by
    intro k h
    by_contra hn
    have hh : 2^1∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬2∣(5:ℕ)) (by simpa using hh.trans h)
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_,by unfold SixSixTwoExclusion; decide,?_⟩
  · intro p hp _
    constructor <;> intro h
    · exact False.elim ((by decide : ¬4∣(3:ℕ)) h.1)
    · exact False.elim ((by decide : ¬4∣(5:ℕ)) h.1)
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
    have hk := hk3 k hx
    subst k
    decide
  · intro p k hp ho
    refine ⟨?_,?_,?_⟩ <;> intro h
    · exact False.elim (hp.not_dvd_one (Nat.dvd_gcd (hpPow h.1) (hpPow h.2)))
    · exact False.elim (hp.not_dvd_one (Nat.dvd_gcd (hpPow h.1) (hpPow h.2)))
    · exact False.elim (hp.not_dvd_one (Nat.dvd_gcd (hpPow h.1) (hpPow h.2)))
  · intro K
    have hempty (a K : ℕ) (hK : K=0) : DyadicSpectrum a K := by
      refine ⟨fun i => False.elim (by have hi := i.isLt; omega),?_,?_⟩
      · intro i j _; omega
      · intro i; have hi := i.isLt; omega
    exact ⟨fun h => hempty 11 K (hk5 K h.1),fun h => hempty 2 K (hk3 K h.1)⟩
  · intro h
    obtain ⟨t,_,ht⟩ := (h 11 (by decide)).1 ⟨by decide,by decide⟩
    exact (by decide : ∀ t : ZMod 11, (3 : ZMod 11)≠t^5) t ht

#print axioms strict_coprime_power_example
end ATK.BealCoprimeExponentResidue
