import ATK.BealIntegratedResidual20261231

namespace ATK.BealOddPrimeSumChannel
open scoped BigOperators
open Finset ATK.BealOddPrimeValuation ATK.BealOddPrimeResidualConsumer

private theorem not_dvd_left_of_dvd_sum {a b l : ℕ}
    (hl : l.Prime) (hab : a.Coprime b) (hs : l ∣ a+b) : ¬ l∣a := by
  intro ha
  have hb : l∣b := by simpa using Nat.dvd_sub hs ha
  have hh := Nat.dvd_gcd ha hb
  rw [hab.gcd_eq_one] at hh
  exact hl.not_dvd_one hh

/-- The complementary sum quotient carries its exact polynomial in the signed
coordinate; a common prime divisor of both factors must be the exponent. -/
theorem sum_quotient_common_prime {a b p G l : ℕ}
    (ha : 0<a) (hp : p.Prime) (hodd : Odd p) (hab : a.Coprime b)
    (he : (a+b)*G=a^p+b^p) (hl : l.Prime)
    (hs : l∣a+b) (hg : l∣G) : l=p := by
  letI : Fact l.Prime := ⟨hl⟩
  have hgeo := geom_sum₂_mul (a:ℤ) (-(b:ℤ)) p
  rw [hodd.neg_pow] at hgeo
  have heI := congrArg (fun n : ℕ => (n:ℤ)) he
  push_cast at heI
  have hEq : (G:ℤ) = ∑ i ∈ range p, (a:ℤ)^i * (-(b:ℤ))^(p-1-i) := by
    apply (mul_right_inj' (show (a:ℤ)+(b:ℤ) ≠ 0 by positivity)).mp
    linear_combination heI - hgeo
  have hZ := congrArg (fun n : ℤ => (n : ZMod l)) hEq
  push_cast at hZ
  have hAB : (a:ZMod l) + (b:ZMod l) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a+b) l).mpr hs
  have hneg : -(b:ZMod l)=(a:ZMod l) := by linear_combination -hAB
  rw [hneg, geom_sum₂_self] at hZ
  rw [(ZMod.natCast_eq_zero_iff G l).mpr hg] at hZ
  have han : (a:ZMod l) ≠ 0 :=
    fun h => not_dvd_left_of_dvd_sum hl hab hs ((ZMod.natCast_eq_zero_iff a l).mp h)
  have hpl : (p:ZMod l)=0 := (mul_eq_zero.mp hZ.symm).resolve_right (pow_ne_zero _ han)
  exact ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p l).mp hpl)).resolve_left hl.ne_one

/-- For a nonramified prime of the complementary factor, the signed ratio
has exact order p. -/
theorem sum_quotient_prime_order {a b p G l : ℕ}
    (ha : 0<a) (hp : p.Prime) (hodd : Odd p) (hab : a.Coprime b)
    (he : (a+b)*G=a^p+b^p) (hl : l.Prime) (hlp : l≠p)
    (hg : l∣G) : p∣l-1 := by
  letI : Fact l.Prime := ⟨hl⟩
  have hns : ¬l∣a+b := fun hs => hlp (sum_quotient_common_prime ha hp hodd hab he hl hs hg)
  have hZ := congrArg (fun n : ℕ => (n:ZMod l)) he
  push_cast at hZ
  rw [(ZMod.natCast_eq_zero_iff G l).mpr hg, mul_zero] at hZ
  have hbz : (b:ZMod l)≠0 := by
    intro hbz
    rw [hbz,zero_pow hp.ne_zero,add_zero] at hZ
    have haz : (a:ZMod l)=0 := eq_zero_of_pow_eq_zero hZ.symm
    apply hns
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [haz,hbz]
  let u : ZMod l := (a:ZMod l)/(-(b:ZMod l))
  have hneg : (-(b:ZMod l)) ≠ 0 := neg_ne_zero.mpr hbz
  have hu : u^p=1 := by
    unfold u
    rw [div_pow, hodd.neg_pow]
    apply (div_eq_iff (neg_ne_zero.mpr (pow_ne_zero _ hbz))).mpr
    linear_combination -hZ
  have hu1 : u≠1 := by
    intro h
    have hh := (div_eq_iff hneg).mp h
    rw [one_mul] at hh
    apply hns
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination hh
  have hun : u≠0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at hu
    exact zero_ne_one hu
  have hord : orderOf u=p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hu)).resolve_left
      (fun h => hu1 (orderOf_eq_one_iff.mp h))
  rw [←hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hun)

/-- A primitive sum with repeated odd prime and output exponent > 2
must expose a nonramified prime channel. The full quotient is preserved. -/
theorem sum_repeated_prime_support {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 2<q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (he : a^p+b^p=c^q) : PrimeChannel c p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3≤p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := hodd
    omega
  obtain ⟨G,hG⟩ := hodd.nat_add_dvd_pow_add_pow (x:=a) (y:=b)
  have hG0 : G≠0 := by
    intro h
    rw [h,mul_zero] at hG
    have := pow_pos ha p
    omega
  have hfac : (a+b)*G=c^q := hG.symm.trans he
  have hG1 : G≠1 := by
    intro h
    rw [h,mul_one] at hG
    have hA : a≤a^p := Nat.le_self_pow hp.ne_zero a
    have hB : b≤b^p := Nat.le_self_pow hp.ne_zero b
    by_cases h2 : 1<a
    · have ham : a^3≤a^p := Nat.pow_le_pow_right ha hp3
      have ha3 : a<a^3 := by simpa using Nat.pow_lt_pow_right h2 (show 1<3 by decide)
      omega
    by_cases h2' : 1<b
    · have hbm : b^3≤b^p := Nat.pow_le_pow_right hb hp3
      have hb3 : b<b^3 := by simpa using Nat.pow_lt_pow_right h2' (show 1<3 by decide)
      omega
    have ha1 : a=1 := by omega
    have hb1 : b=1 := by omega
    simp only [ha1,hb1,one_pow] at he
    by_cases hc1 : c=1
    · simp [hc1] at he
    have hc2 : 2≤c := by omega
    have h3 := Nat.pow_le_pow_left hc2 q
    have h4 : 2^3≤(2:ℕ)^q := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hGp : G≠p := by
    intro h
    have hpc : p∣c := hp.dvd_of_dvd_pow (by rw [←hfac,h]; exact dvd_mul_left p (a+b))
    have hpd := (sum_ramified_valuation hp hodd (by omega : q≠0) ha hb hc hab he).2 hpc
    have h2dvd : p^2∣a+b := dvd_trans (pow_dvd_pow p (by omega : 2≤q-1)) hpd.2
    have hsq : p^2≤a+b := Nat.le_of_dvd (by omega) h2dvd
    have hA : a^3≤a^p := Nat.pow_le_pow_right ha hp3
    have hB : b^3≤b^p := Nat.pow_le_pow_right hb hp3
    rw [h,mul_comm (a+b) p] at hG
    by_cases hab' : a≤b
    · have hpb : p≤b := by
        by_contra! hn
        nlinarith
      have hlarge : p*(a+b)<b^3 := by
        have h1 : a+b≤2*b := by omega
        have h2 := Nat.mul_le_mul_left p h1
        have h3 : 3≤b := by omega
        have h4 : p* (2*b) < b^3 := by
          have h5 := Nat.mul_le_mul hpb h3
          have h6 : p*2<b*b := by omega
          calc p*(2*b) = (p*2)*b := by ring
               _ < (b*b)*b := Nat.mul_lt_mul_of_pos_right h6 hb
               _ = b^3 := by ring
        omega
      omega
    · have hpa : p≤a := by
        by_contra! hn
        nlinarith
      have hlarge : p*(a+b)<a^3 := by
        have h1 : a+b≤2*a := by omega
        have h2 := Nat.mul_le_mul_left p h1
        have h3 : 3≤a := by omega
        have h4 : p*(2*a)<a^3 := by
          have h5 := Nat.mul_le_mul hpa h3
          have h6 : p*2<a*a := by omega
          calc p*(2*a) = (p*2)*a := by ring
               _ < (a*a)*a := Nat.mul_lt_mul_of_pos_right h6 ha
               _ = a^3 := by ring
        omega
      omega
  by_contra! hnone
  have hsingle : G.factorization = Finsupp.single p (G.factorization p) := by
    ext l
    by_cases hlp : l=p
    · subst l; simp
    simp [Finsupp.single_eq_of_ne hlp]
    by_contra hn
    have hl : l.Prime := by
      by_contra h
      exact hn ((Nat.factorization_eq_zero_iff G l).mpr (Or.inl h))
    have hlg : l∣G := by
      by_contra h
      exact hn (Nat.factorization_eq_zero_of_not_dvd h)
    have hlc : l∣c := hl.dvd_of_dvd_pow (by rw [←hfac]; exact dvd_mul_left l (a+b) |>.trans (by exact Nat.mul_dvd_mul_left _ hlg))
    exact hnone ⟨l, hl, hlc, sum_quotient_prime_order ha hp hodd hab hG.symm hl hlp hlg, hlp⟩
  have hpG : G=p^(G.factorization p) := Nat.eq_pow_of_factorization_eq_single hG0 hsingle
  have hval : G.factorization p≤1 := by
    by_cases hpg : p∣G
    · have hpc : p∣c := hp.dvd_of_dvd_pow (by rw [←hfac]; exact dvd_mul_of_dvd_right hpg _)
      have hLTE := (sum_ramified_valuation hp hodd (by omega : q≠0) ha hb hc hab he).2 hpc
      have hf := congrArg (padicValNat p) hfac
      rw [padicValNat.mul (by omega) hG0,padicValNat.pow] at hf
      rw [Nat.factorization_def G hp]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpg]
  have hk : G.factorization p=0 ∨ G.factorization p=1 := by omega
  rcases hk with hk|hk
  · rw [hpG,hk,pow_zero] at hG1
    exact hG1 rfl
  · rw [hpG,hk,pow_one] at hGp
    exact hGp rfl

/-- Exclude all outputs supported solely on primes with no permitted
cyclotomic channel. This is an infinite class, not a bounded search. -/
theorem no_sum_without_prime_channel {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 2<q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (hs : ∀ l : ℕ, l.Prime → l∣c → l≠p → ¬p∣l-1) :
    a^p+b^p≠c^q := by
  intro he
  obtain ⟨l,hl,hlc,hlm,hlp⟩ := sum_repeated_prime_support hp hodd hq ha hb hc hab he
  exact hs l hl hlc hlp hlm

theorem no_sum_prime_power_output {a b p q k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 2<q)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) :
    a^p+b^p≠(p^k)^q := by
  apply no_sum_without_prime_channel hp hodd hq ha hb (pow_pos hp.pos _) hab
  intro l hl hlc hlp _
  exact hlp (((Nat.dvd_prime hp).mp (hl.dvd_of_dvd_pow hlc)).resolve_left hl.ne_one)

def SumPrimeRestriction (c x y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p∣x → p∣y → PrimeChannel c p

theorem sum_prime_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hz : 2<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : SumPrimeRestriction c x y := by
  intro p hp hodd hx hy
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have hnew : (a^u)^p+(b^v)^p=c^z := by
    rw [←pow_mul,←pow_mul,mul_comm u p,mul_comm v p,←hu,←hv]
    exact he
  exact sum_repeated_prime_support hp hodd hz (pow_pos ha _) (pow_pos hb _) hc
    ((hab.pow_left u).pow_right v) hnew

#print axioms no_sum_without_prime_channel
#print axioms no_sum_prime_power_output
#print axioms sum_prime_restriction_of_solution
#print axioms sum_repeated_prime_support
#print axioms sum_quotient_common_prime
#print axioms sum_quotient_prime_order
end ATK.BealOddPrimeSumChannel
