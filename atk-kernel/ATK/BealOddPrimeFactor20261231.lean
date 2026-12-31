import ATK.BealOddPrimeValuation20261231
namespace ATK.BealOddPrimeFactor
open ATK.BealFermatDescent ATK.BealOddPrimeValuation
theorem coprime_power_factor {d q a n : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0)
    (hcop : d.Coprime q) (he : d*q = a^n) : ∃ t : ℕ, q = t^n := by
  have hdiv : ∀ p : ℕ, n ∣ q.factorization p := by
    intro p
    by_cases hz : q.factorization p = 0
    · simp [hz]
    have hprime : p.Prime := by
      by_contra hp
      exact hz ((Nat.factorization_eq_zero_iff q p).mpr (Or.inl hp))
    have hpq : p ∣ q := by
      by_contra h
      exact hz (Nat.factorization_eq_zero_of_not_dvd h)
    have hpd : ¬ p ∣ d := by
      intro hp
      have hh := Nat.dvd_gcd hp hpq
      rw [hcop.gcd_eq_one] at hh
      exact hprime.not_dvd_one hh
    have h := congrArg (fun m : ℕ => m.factorization p) he
    rw [Nat.factorization_mul hd hq,Nat.factorization_pow,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd,zero_add,Finsupp.smul_apply] at h
    exact ⟨a.factorization p,by simpa [nsmul_eq_mul] using h⟩
  refine ⟨∏ p ∈ q.factorization.support, p ^ (q.factorization p / n), ?_⟩
  calc q = q.factorization.prod (fun p e => p^e) :=
      (Nat.prod_factorization_pow_eq_self hq).symm
    _ = ∏ p ∈ q.factorization.support, (p ^ (q.factorization p / n))^n := by
      unfold Finsupp.prod
      apply Finset.prod_congr rfl
      intro p _
      rw [←pow_mul,Nat.div_mul_cancel (hdiv p)]
    _ = _ := Finset.prod_pow _ _ _


/-- A common prime divisor of the difference and its geometric quotient
is necessarily the repeated prime. -/
theorem common_prime_eq_repeated {b c d p l : ℕ} (hcd : c=b+d)
    (hbd : b.Coprime d) (hp : p.Prime) (hl : l.Prime)
    (hld : l∣d) (hlG : l∣geometricDifference b c p) : l=p := by
  have hmod : c ≡ b [MOD l] := by
    rw [hcd,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hld,add_zero,Nat.mod_mod]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hg := geometricDifference_mod hmod k
  have hk' : p=k+1 := hk
  rw [←hk'] at hg
  have hh : l∣p*b^k := by
    rw [Nat.dvd_iff_mod_eq_zero] at hlG ⊢
    change geometricDifference b c p % l = (p*b^k)%l at hg
    exact hg.symm.trans hlG
  rcases hl.dvd_mul.mp hh with h|h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hl.ne_one
  · have hG := Nat.dvd_gcd (hl.dvd_of_dvd_pow h) hld
    rw [hbd.gcd_eq_one] at hG
    exact (hl.not_dvd_one hG).elim

/-- For the exact primitive equation, coprimality of the two unramified
factors gives their common positive degree without a new conjecture. -/
theorem difference_unramified_split {a b c p q : ℕ}
    (hp : p.Prime) (hq : q ≠ 0)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (hpa : ¬p∣a)
    (h : a^q+b^p=c^p) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧ r.Coprime s ∧
      c=b+r^q ∧ geometricDifference b c p=s^q ∧ a=r*s := by
  have hbc : b<c := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn p
    have hpos := pow_pos ha q
    omega
  let d := c-b
  have hcd : c=b+d := by dsimp [d]; omega
  let G := geometricDifference b c p
  have he : d*G=a^q := by have hh := geometricDifference_factor hcd p; change d*geometricDifference b c p=a^q; omega
  have hnD : d ≠ 0 := by dsimp [d]; omega
  have hnG : G ≠ 0 := by intro hh; rw [hh,mul_zero] at he; exact (pow_ne_zero _ ha.ne') he.symm
  have hbd : b.Coprime d := by
    apply Nat.coprime_of_dvd
    intro l hl hlb hld
    have hla : l∣a := by
      apply hl.dvd_of_dvd_pow (n:=q)
      rw [←he]
      exact dvd_mul_of_dvd_left hld _
    have hh := Nat.dvd_gcd hla hlb
    rw [hab.gcd_eq_one] at hh
    exact hl.not_dvd_one hh
  have hpd : ¬p∣d := by
    intro hpD
    exact hpa (hp.dvd_of_dvd_pow (by rw [←he]; exact dvd_mul_of_dvd_left hpD _))
  have hcop : d.Coprime G := geometricDifference_coprime hcd hbd hp hpd
  obtain ⟨s,hs⟩ := coprime_power_factor hq hnD hnG hcop he
  obtain ⟨r,hr⟩ := coprime_power_factor hq hnG hnD hcop.symm (by rw [mul_comm]; exact he)
  have hrs : r*s = a := by
    apply Nat.pow_left_injective hq
    change (r*s)^q=a^q
    rw [mul_pow,← hr,← hs,he]
  have hcoprs : r.Coprime s := by
    apply Nat.coprime_of_dvd
    intro l hl hlr hls
    have hld : l∣d := by rw [hr]; exact dvd_pow hlr hq
    have hlG : l∣G := by rw [hs]; exact dvd_pow hls hq
    have hh := Nat.dvd_gcd hld hlG
    rw [hcop.gcd_eq_one] at hh
    exact hl.not_dvd_one hh
  have hrn : r ≠ 0 := by
    intro hh
    rw [hh,zero_pow hq] at hr
    exact hnD hr
  have hsn : s ≠ 0 := by
    intro hh
    rw [hh,zero_pow hq] at hs
    exact hnG hs
  exact ⟨r,s,Nat.pos_of_ne_zero hrn,Nat.pos_of_ne_zero hsn,
    hcoprs,by rwa [←hr],hs,hrs.symm⟩

#print axioms coprime_power_factor
#print axioms common_prime_eq_repeated
#print axioms difference_unramified_split
end ATK.BealOddPrimeFactor
