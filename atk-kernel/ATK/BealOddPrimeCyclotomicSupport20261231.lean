import ATK.BealOddPrimeRamifiedFactor20261231

namespace ATK.BealOddPrimeCyclotomicSupport
open ATK.BealFermatDescent ATK.BealOddPrimeFactor

/-- Every nonramified prime in the exact geometric quotient has order p.
The statement keeps the prime, the quotient, and both coprime bases. -/
theorem prime_div_geometric_order {b c d p l : ℕ} (hcd : c=b+d)
    (hbd : b.Coprime d) (hp : p.Prime) (hl : l.Prime)
    (hlp : l ≠ p) (hlG : l∣geometricDifference b c p) :
    p∣l-1 := by
  letI : Fact l.Prime := ⟨hl⟩
  have hld : ¬ l∣d := fun h => hlp (common_prime_eq_repeated hcd hbd hp hl h hlG)
  have he := geometricDifference_factor hcd p
  have heZ := congrArg (fun n : ℕ => (n : ZMod l)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at heZ
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hlG,mul_zero,add_zero] at heZ
  have hbz : (b : ZMod l) ≠ 0 := by
    intro hbz
    rw [hbz,zero_pow hp.ne_zero] at heZ
    have hcz : (c : ZMod l)=0 := eq_zero_of_pow_eq_zero heZ
    have hcdZ := congrArg (fun n : ℕ => (n : ZMod l)) hcd
    simp only [Nat.cast_add,hbz,hcz,zero_add] at hcdZ
    exact hld ((ZMod.natCast_eq_zero_iff _ _).mp hcdZ.symm)
  let u : ZMod l := (c : ZMod l)/(b : ZMod l)
  have hu : u^p=1 := by
    unfold u
    rw [div_pow,heZ,div_self (pow_ne_zero _ hbz)]
  have hu1 : u≠1 := by
    intro hh
    have hcb := (div_eq_iff hbz).mp hh
    rw [one_mul] at hcb
    have hcdZ := congrArg (fun n : ℕ => (n : ZMod l)) hcd
    simp only [Nat.cast_add] at hcdZ
    have hdz : (d : ZMod l)=0 := by linear_combination hcb-hcdZ
    exact hld ((ZMod.natCast_eq_zero_iff _ _).mp hdz)
  have hun : u≠0 := by intro hh; simp [hh,hp.ne_zero] at hu
  have horder : orderOf u=p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hu)).resolve_left
      (fun h => hu1 (orderOf_eq_one_iff.mp h))
  rw [←horder]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hun)

private theorem geom_ge_n {b c : ℕ} (hb : 0<b) (hc : 0<c) (n : ℕ) :
    n ≤ geometricDifference b c n := by
  induction n with
  | zero => simp [geometricDifference]
  | succ n ih =>
    rw [geometricDifference]
    have h1 : 1 ≤ c^n := pow_pos hc _
    have h2 : geometricDifference b c n ≤ b*geometricDifference b c n := by
      simpa using Nat.mul_le_mul_right (geometricDifference b c n) hb
    omega

theorem geom_gt_p {b c p : ℕ} (hb : 0<b) (hbc : b<c) (hp : p.Prime) :
    p < geometricDifference b c p := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hn' : 0<n := by have := hp.two_le; omega
  have hc : 1<c := by omega
  have hpow : 1<c^n := one_lt_pow₀ hc hn'.ne'
  have hg := geom_ge_n hb (by omega : 0<c) n
  have hm : geometricDifference b c n ≤ b*geometricDifference b c n := by
    simpa using Nat.mul_le_mul_right (geometricDifference b c n) hb
  rw [hn,geometricDifference]
  omega

/-- Necessary prime-support channel of every primitive repeated-prime
difference equation, in both ramified and unramified arms. -/
theorem repeated_prime_support {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (h : a^q+b^p=c^p) :
    ∃ l : ℕ, l.Prime ∧ l∣a ∧ p∣l-1 ∧ l≠p := by
  have hbc : b<c := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn p
    have hpos := pow_pos ha q
    omega
  let d := c-b
  have hcd : c=b+d := by dsimp [d]; omega
  let G := geometricDifference b c p
  have he : d*G=a^q := by
    have hh := geometricDifference_factor hcd p
    change d*geometricDifference b c p=a^q
    omega
  have hbd : b.Coprime d := by
    apply Nat.coprime_of_dvd
    intro l hl hlb hld
    have hla : l∣a := by
      apply hl.dvd_of_dvd_pow (n:=q)
      rw [←he]; exact dvd_mul_of_dvd_left hld _
    have hh := Nat.dvd_gcd hla hlb
    rw [hab.gcd_eq_one] at hh
    exact hl.not_dvd_one hh
  have hgt : p<G := geom_gt_p hb hbc hp
  have hex : ∃ s : ℕ, 1<s ∧ ¬p∣s ∧ s∣G := by
    by_cases hpa : p∣a
    · obtain ⟨r,s,hr,hs,_,hps,_,hG,_⟩ :=
        ATK.BealOddPrimeRamifiedFactor.difference_ramified_split hp hodd hq ha hb hab hpa h
      change G=p*s^q at hG
      have h1 : 1<s := by
        by_contra! hn
        have hS : s=1 := by omega
        simp [hS] at hG
        omega
      exact ⟨s,h1,hps,by rw [hG]; exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) hq.ne') _⟩
    · obtain ⟨r,s,hr,hs,_,_,hG,hA⟩ := difference_unramified_split hp hq.ne' ha hb hab hpa h
      change G=s^q at hG
      have h1 : 1<s := by
        by_contra! hn
        have hS : s=1 := by omega
        simp [hS] at hG
        have := hp.two_le
        omega
      exact ⟨s,h1,fun hps => hpa (by rw [hA]; exact dvd_mul_of_dvd_right hps _),
        by rw [hG]; exact dvd_pow (dvd_refl _) hq.ne'⟩
  obtain ⟨s,hs,hps,hsG⟩ := hex
  obtain ⟨l,hl,hls⟩ := Nat.exists_prime_and_dvd (show s≠1 by omega)
  have hlp : l≠p := fun h => hps (h ▸ hls)
  have hlG := hls.trans hsG
  have hla : l∣a := hl.dvd_of_dvd_pow (by rw [←he]; exact dvd_mul_of_dvd_right hlG _)
  exact ⟨l,hl,hla,prime_div_geometric_order hcd hbd hp hl hlp hlG,hlp⟩

#print axioms prime_div_geometric_order
#print axioms geom_gt_p
#print axioms repeated_prime_support
end ATK.BealOddPrimeCyclotomicSupport
