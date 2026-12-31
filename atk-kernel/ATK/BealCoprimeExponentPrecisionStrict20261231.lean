import ATK.BealCoprimeExponentPrecisionConsumer20261231
namespace ATK.BealCoprimeExponentPrecision
open ATK.BealCoprimeExponentResidue ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference

/-- All-distinct prime-exponent parameter tuple; not a Diophantine solution.
It witnesses strictness relative to the entire preceding input domain. -/
theorem strict_coprime_precision_example :
    (0<(2:ℕ) ∧ 0<(7:ℕ) ∧ 0<(57:ℕ) ∧ 2<(3:ℕ) ∧ 2<(5:ℕ) ∧ 2<(7:ℕ)) ∧
    (¬3∣Nat.gcd 3 (Nat.gcd 5 7) ∧ ¬4∣Nat.gcd 3 (Nat.gcd 5 7)) ∧
    (¬(4∣(3:ℕ) ∧ 4∣(5:ℕ) ∧ 2∣(7:ℕ)) ∧
     ¬(4∣(3:ℕ) ∧ 2∣(5:ℕ) ∧ 4∣(7:ℕ)) ∧
     ¬(2∣(3:ℕ) ∧ 4∣(5:ℕ) ∧ 4∣(7:ℕ))) ∧
    Nat.Coprime 2 7 ∧ Q4PrimeRestriction 2 7 3 5 7 ∧
    Q4CubicExactRestrictionFourthNonresidue 2 7 57 3 5 7 ∧
    Q4CubicEighthRestriction 2 7 57 3 5 7 ∧
    Q4CubicBothThirdRestriction 2 7 57 3 5 7 ∧
    Q4OddCubicRestriction 2 7 57 3 5 7 ∧
    Q4PrimeFiveRestriction 2 7 57 3 5 7 ∧
    Q4EvenLiftRestriction 2 7 57 3 5 7 ∧
    Q4UnifiedPrimeRestriction 2 7 57 3 5 7 ∧
    Q4CubicLiftSupportRestriction 2 7 57 3 5 7 ∧
    UnitBaseRestriction 2 7 57 3 5 7 ∧ RegularExponentRestriction 3 5 7 ∧
    Q4OddEvenEvenExclusion 2 7 57 3 5 7 ∧ OutputPrimeSpectrumRestriction 57 3 5 ∧
    AllPrimePowerRestriction 2 7 57 3 5 7 ∧ DyadicDifferenceRestriction 2 7 3 5 7 ∧
    SixSixTwoExclusion 3 5 7 ∧ CoprimePowerRestriction 2 7 57 3 5 7 ∧ ¬PrecisionRestriction 2 7 57 3 5 7 := by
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
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_,by unfold SixSixTwoExclusion; decide,?_,?_⟩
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
  · intro p k hp hodd hx hy hp57
    have he : p=3 ∨ p=19 := by
      rcases hp.dvd_mul.mp (show p∣3*19 from hp57) with h|h
      · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one)
      · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 19)).mp h).resolve_left hp.ne_one)
    have hk := hk3 k hx
    subst k
    rcases he with rfl|rfl <;> decide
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
    exact ⟨fun h => hempty 2 K (hk5 K h.1),fun h => hempty 7 K (hk3 K h.1)⟩
  · intro l hp
    have h2 : l∣(2:ℕ) → l=2 :=
      fun h => ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hp.ne_one
    have h7 : l∣(7:ℕ) → l=7 :=
      fun h => ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left hp.ne_one
    have h57 : l∣(57:ℕ) → l=3 ∨ l=19 := by
      intro hd
      rcases hp.dvd_mul.mp (show l∣3*19 from hd) with h|h
      · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one)
      · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 19)).mp h).resolve_left hp.ne_one)
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨hd,_⟩
      have hl := h2 hd
      subst l
      decide
    · rintro ⟨hd,_⟩
      have hl := h7 hd
      subst l
      decide
    · rintro ⟨hd,_,_⟩
      rcases h57 hd with rfl|rfl <;> decide
    · rintro ⟨hd,_,_⟩
      rcases h57 hd with rfl|rfl <;> decide
  · intro h
    obtain ⟨t,_,hb,hc⟩ := (h 8).1 ⟨by decide,by decide⟩
    have he : (7 : ZMod 8)^5 = (57 : ZMod 8)^7 := by
      change ((7:ℕ):ZMod 8)^5 = ((57:ℕ):ZMod 8)^7
      rw [hb,hc,←pow_mul,←pow_mul]
    exact (by decide : (7:ZMod 8)^5 ≠ (57:ZMod 8)^7) he

#print axioms strict_coprime_precision_example
end ATK.BealCoprimeExponentPrecision
