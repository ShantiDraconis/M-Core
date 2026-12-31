import ATK.BealTwoAdicResidual20261231
import ATK.DarmonMerelSeis

/-!
Recovered from beal-proof, revision 46f17307d6918831444d4cacdc047f0a86f4b596,
BealPrizeProof/SixSixTwo.lean blob df5c78e0866a8064bea8039b6eb0ef3f513aaaef.
The primitive Euler producer is already native in ATK.DarmonMerelSeis.
This module transports the historical nonprimitive extension and full
signature exclusion directly into the current FullSpectrum residual.
-/
namespace ATK.BealFermatDescent
open ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference

/-- Recovered historical normalization; no coprimality hypothesis. -/
theorem sixth_add_sixth_ne_sq_recovered {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) :
    A ^ 6 + B ^ 6 ≠ C ^ 2 := by
  intro h
  obtain ⟨g,A',B',hg,hcop,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left B hA)
  have hA' : 0<A' := Nat.pos_of_mul_pos_right hA
  have hB' : 0<B' := Nat.pos_of_mul_pos_right hB
  have hdiv : (g^3)^2∣C^2 := ⟨A'^6+B'^6,by rw [←h]; ring⟩
  obtain ⟨C',rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hdiv
  have hg6 : 0 < g^6 := pow_pos hg 6
  have h' : g^6*(A'^6+B'^6)=g^6*C'^2 := by
    rw [show g^6*(A'^6+B'^6)=(A'*g)^6+(B'*g)^6 by ring,h]
    ring
  exact ATK.DarmonMerelSeis.dmSq_seis A' B' C' hA' hB' hcop (Nat.eq_of_mul_eq_mul_left hg6 h')

/-- Entire (6r,6s,2t) signature family is empty without any extra
arithmetic assumptions, reusing the archived native proof. -/
theorem no_solution_six_six_two_recovered {A B C x y z : ℕ}
    (hx : 6∣x) (hy : 6∣y) (hz : 2∣z) (hA : 0<A) (hB : 0<B) :
    A^x+B^y≠C^z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  intro h
  exact sixth_add_sixth_ne_sq_recovered (C:=C^c) (pow_pos hA a) (pow_pos hB b)
    (by simpa only [←pow_mul,mul_comm] using h)

def SixSixTwoExclusion (x y z : ℕ) : Prop := ¬(6∣x ∧ 6∣y ∧ 2∣z)

theorem six_six_two_exclusion_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (he : a^x+b^y=c^z) : SixSixTwoExclusion x y z := by
  rintro ⟨hx,hy,hz⟩
  exact no_solution_six_six_two_recovered hx hy hz ha hb he

def ExclusaoResidualDescidaFullSpectrumSixSixTwo : Prop :=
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
    AllPrimePowerRestriction a b c x y z →
    DyadicDifferenceRestriction a b x y z →
    SixSixTwoExclusion x y z → a^x+b^y ≠ c^z

theorem full_spectrum_iff_six_six_two :
    ExclusaoResidualDescidaFullSpectrum ↔ ExclusaoResidualDescidaFullSpectrumSixSixTwo := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy
      (six_six_two_exclusion_of_solution ha hb hEq) hEq

theorem descent_iff_full_spectrum_six_six_two :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaFullSpectrumSixSixTwo :=
  descent_iff_full_spectrum.trans full_spectrum_iff_six_six_two

/-- Concrete strict reduction of the old FullSpectrum input domain.
The tuple (2,3,13;6,6,4) is a parameter-domain point, not an equation
solution. Every previous filter is satisfied, and Euler excludes the
whole signature family, including this point. -/
theorem strict_six_six_two_full_spectrum_example :
    (0<(2:ℕ) ∧ 0<(3:ℕ) ∧ 0<(13:ℕ) ∧ 2<(6:ℕ) ∧ 2<(4:ℕ)) ∧
    (¬3∣Nat.gcd 6 (Nat.gcd 6 4) ∧ ¬4∣Nat.gcd 6 (Nat.gcd 6 4)) ∧
    (¬(4∣(6:ℕ) ∧ 4∣(6:ℕ) ∧ 2∣(4:ℕ)) ∧
     ¬(4∣(6:ℕ) ∧ 2∣(6:ℕ) ∧ 4∣(4:ℕ)) ∧
     ¬(2∣(6:ℕ) ∧ 4∣(6:ℕ) ∧ 4∣(4:ℕ))) ∧
    Nat.Coprime 2 3 ∧ Q4PrimeRestriction 2 3 6 6 4 ∧
    Q4CubicExactRestrictionFourthNonresidue 2 3 13 6 6 4 ∧
    Q4CubicEighthRestriction 2 3 13 6 6 4 ∧
    Q4CubicBothThirdRestriction 2 3 13 6 6 4 ∧
    Q4OddCubicRestriction 2 3 13 6 6 4 ∧
    Q4PrimeFiveRestriction 2 3 13 6 6 4 ∧
    Q4EvenLiftRestriction 2 3 13 6 6 4 ∧
    Q4UnifiedPrimeRestriction 2 3 13 6 6 4 ∧
    Q4CubicLiftSupportRestriction 2 3 13 6 6 4 ∧
    UnitBaseRestriction 2 3 13 6 6 4 ∧ RegularExponentRestriction 6 6 4 ∧
    Q4OddEvenEvenExclusion 2 3 13 6 6 4 ∧ OutputPrimeSpectrumRestriction 13 6 6 ∧
    AllPrimePowerRestriction 2 3 13 6 6 4 ∧ DyadicDifferenceRestriction 2 3 6 6 4 ∧
    ¬SixSixTwoExclusion 6 6 4 := by
  have h4 : ∀ p k : ℕ, p.Prime → Odd p → ¬p^(k+1)∣(4:ℕ) := by
    intro p k hp ho hd
    have hp4 : p∣(4:ℕ) := (dvd_pow (dvd_refl p) (by omega : k+1≠0)).trans hd
    have hp2 : p∣(2:ℕ) := hp.dvd_of_dvd_pow (n:=2) (by simpa using hp4)
    have heq : p=2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2).resolve_left hp.ne_one
    exact (by decide : ¬Odd (2:ℕ)) (heq ▸ ho)
  have hk6 : ∀ k : ℕ, 2^k∣(6:ℕ) → k≤1 := by
    intro k h
    by_contra hn
    have hh : 2^2∣2^k := pow_dvd_pow 2 (by omega)
    exact (by decide : ¬(4:ℕ)∣6) (by simpa using hh.trans h)
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,by unfold UnitBaseRestriction; decide,?_,?_,?_,?_,?_,by unfold SixSixTwoExclusion; decide⟩
  · intro p hp _
    constructor <;> intro h
    all_goals exact False.elim ((by decide : ¬4∣(6:ℕ)) h.1)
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
    intro p hp _ hodd h
    change p∣2 at h
    exact hodd (((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hp.ne_one)
  · intro u v w hu hv hw hve hwe
    constructor <;> intro h <;> omega
  · intro p k hp hodd hx hy hp13
    have hp' : p=13 := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hp13).resolve_left hp.ne_one
    subst p
    have hk := hk6 k hx
    have hdiv : 2^(k+1)∣2^2 := pow_dvd_pow 2 (by omega)
    exact hdiv.trans (by decide)
  · intro p k hp ho
    refine ⟨?_,?_,?_⟩ <;> intro h
    · exact False.elim (h4 p k hp ho h.2)
    · exact False.elim (h4 p k hp ho h.2)
    · have hp6 : p∣(6:ℕ) := (dvd_pow (dvd_refl p) (by omega : k+1≠0)).trans h.1
      have hp' : p=3 := by
        rcases hp.dvd_mul.mp (show p∣2*3 from hp6) with h2|h3
        · have heq := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h2).resolve_left hp.ne_one
          exact False.elim ((by decide : ¬Odd (2:ℕ)) (heq ▸ ho))
        · exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one
      subst p
      have hk : k=0 := by
        by_contra hn
        have hh : 3^2∣3^(k+1) := pow_dvd_pow 3 (by omega)
        exact (by decide : ¬(9:ℕ)∣6) (by simpa using hh.trans h.1)
      subst k
      exact ⟨13,by decide,by decide,by decide,by decide⟩
  · intro K
    have hempty (a K : ℕ) (hK : K≤1) : DyadicSpectrum a K := by
      have h : K-1=0 := by omega
      refine ⟨fun i => False.elim (by have hi := i.isLt; omega : False),?_,?_⟩
      · intro i j _
        omega
      · intro i
        have hi := i.isLt
        omega
    exact ⟨fun h => hempty 2 K (hk6 K h.1),fun h => hempty 3 K (hk6 K h.1)⟩

#print axioms sixth_add_sixth_ne_sq_recovered
#print axioms no_solution_six_six_two_recovered
#print axioms six_six_two_exclusion_of_solution
#print axioms full_spectrum_iff_six_six_two
#print axioms descent_iff_full_spectrum_six_six_two
#print axioms strict_six_six_two_full_spectrum_example
end ATK.BealFermatDescent
