import ATK.BealAllPrimeOrientationResidual20261231

namespace ATK.BealPrimePowerChannel
open ATK.BealFermatDescent ATK.BealOddPrimeValuation ATK.BealOddPrimeFactor
open ATK.BealOddPrimeSumChannel ATK.BealOddPrimeCyclotomicSupport
open scoped BigOperators

/-- Expose the exact complementary factor witness without forgetting the prime location. -/
theorem sum_repeated_prime_exact_quotient {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 2<q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (he : a^p+b^p=c^q) : ∃ G l : ℕ, (a+b)*G=a^p+b^p ∧ l.Prime ∧ l∣c ∧ l≠p ∧ l∣G := by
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
    exact hnone G l hG.symm hl hlc hlp hlg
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

theorem difference_repeated_prime_exact_quotient {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (h : a^q+b^p=c^p) :
    ∃ l : ℕ, l.Prime ∧ l∣a ∧ l≠p ∧ l∣geometricDifference b c p := by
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
  have hgt : p<G := ATK.BealOddPrimeCyclotomicSupport.geom_gt_p hb hbc hp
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
  exact ⟨l,hl,hla,hlp,hlG⟩


/-- The full prime power is recovered from the order of the powered ratio. -/
theorem order_lift_prime_power {M : Type*} [Monoid M] {u : M} {p k : ℕ}
    (hp : p.Prime) (h : orderOf (u^(p^k))=p) : orderOf u=p^(k+1) := by
  have hpow : u^(p^(k+1))=1 := by
    calc u^(p^(k+1)) = (u^(p^k))^p := by rw [pow_succ,pow_mul]
      _ = (u^(p^k))^(orderOf (u^(p^k))) := congrArg (fun n : ℕ => (u^(p^k))^n) h.symm
      _ = 1 := pow_orderOf_eq_one _
  obtain ⟨j,hj,heq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
  have hneq : j=k+1 := by
    by_contra hn
    have hjk : j≤k := by omega
    have hd : orderOf u∣p^k := by
      rw [heq]
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr hjk
    have hU := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hU,orderOf_one] at h
    exact hp.ne_one h.symm
  rw [heq,hneq]

theorem sum_quotient_order_exact {a b p G l : ℕ}
    (ha : 0<a) (hp : p.Prime) (hodd : Odd p) (hab : a.Coprime b)
    (he : (a+b)*G=a^p+b^p) (hl : l.Prime) (hlp : l≠p)
    (hg : l∣G) : letI : Fact l.Prime := ⟨hl⟩; orderOf ((a:ZMod l)/(-(b:ZMod l)))=p := by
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
  exact hord

theorem difference_quotient_order_exact {b c d p l : ℕ} (hcd : c=b+d)
    (hbd : b.Coprime d) (hp : p.Prime) (hl : l.Prime)
    (hlp : l ≠ p) (hlG : l∣geometricDifference b c p) :
    letI : Fact l.Prime := ⟨hl⟩; orderOf ((c:ZMod l)/(b:ZMod l))=p := by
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
  exact horder

#print axioms sum_quotient_order_exact
#print axioms difference_quotient_order_exact
#print axioms sum_repeated_prime_exact_quotient
#print axioms difference_repeated_prime_exact_quotient
#print axioms order_lift_prime_power
end ATK.BealPrimePowerChannel
