import ATK.BealPrimePowerLift20261231
import ATK.BealOddPrimeRamifiedFactor20261231

namespace ATK.BealPrimePowerRamified
open scoped BigOperators
open Finset ATK.BealFermatDescent ATK.BealOddPrimeFactor ATK.BealOddPrimeValuation
open ATK.BealOddPrimeRamifiedFactor ATK.BealDyadicSumRamification ATK.BealPrimePowerLift

/- Exact earlier local source proof from ATK.BealOddPrimeSumChannel,
blob 212b88d17fc8928df6492186b0fb2e16548a5383. Narrow import avoids
unavailable FltRegular server sidecars in the broad import closure. -/
private theorem not_dvd_left_of_dvd_sum {a b l : ℕ}
    (hl : l.Prime) (hab : a.Coprime b) (hs : l ∣ a+b) : ¬ l∣a := by
  intro ha
  have hb : l∣b := by simpa using Nat.dvd_sub hs ha
  have hh := Nat.dvd_gcd ha hb
  rw [hab.gcd_eq_one] at hh
  exact hl.not_dvd_one hh

private theorem sum_quotient_common_prime {a b p G l : ℕ}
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
  have hAB : (a:ZMod l)+(b:ZMod l)=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a+b) l).mpr hs
  have hneg : -(b:ZMod l)=(a:ZMod l) := by linear_combination -hAB
  rw [hneg,geom_sum₂_self] at hZ
  rw [(ZMod.natCast_eq_zero_iff G l).mpr hg] at hZ
  have han : (a:ZMod l) ≠ 0 := fun h =>
    not_dvd_left_of_dvd_sum hl hab hs ((ZMod.natCast_eq_zero_iff a l).mp h)
  have hpl : (p:ZMod l)=0 := (mul_eq_zero.mp hZ.symm).resolve_right (pow_ne_zero _ han)
  exact ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p l).mp hpl)).resolve_left hl.ne_one

/-- Natural ramified sum decomposition. The repeated prime p occurs
exactly once in the signed geometric quotient; extract both powers
after accounting for that factor. -/
theorem sum_ramified_power_split {a b c p n : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : p.Prime) (hpo : Odd p)
    (hn : 0<n) (hab : a.Coprime b) (hpc : p∣c) (he : a^p+b^p=c^n) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧ ¬p∣s ∧
      a+b=p^(n-1)*r^n ∧ (a+b)*(p*s^n)=c^n ∧ c=p*r*s := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨G,hG⟩ := hpo.nat_add_dvd_pow_add_pow (x:=a) (y:=b)
  have hfac : (a+b)*G=c^n := hG.symm.trans he
  have hnD : a+b≠0 := by omega
  have hnG : G≠0 := by
    intro hz
    rw [hz,mul_zero] at hfac
    exact (pow_ne_zero _ hc.ne') hfac.symm
  have hval := ((sum_ramified_valuation hp hpo hn.ne' ha hb hc hab he).2 hpc).1
  have hmul := congrArg (padicValNat p) hfac
  rw [padicValNat.mul hnD hnG,padicValNat.pow] at hmul
  have hvG : padicValNat p G=1 := by omega
  have hpG : p∣G := (dvd_iff_padicValNat_ne_zero hnG).mpr (by omega)
  obtain ⟨H,hH⟩ := hpG
  have hnH : H≠0 := by intro hz; simp [hz] at hH; exact hnG hH
  have hpH : ¬p∣H := by
    have hh := hvG
    rw [hH,padicValNat.mul hp.ne_zero hnH,padicValNat_self] at hh
    exact fun hn => by have hh' := (dvd_iff_padicValNat_ne_zero hnH).mp hn; omega
  have hcop : (p*(a+b)).Coprime H := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlH
    have hlG : l∣G := by rw [hH]; exact dvd_mul_of_dvd_right hlH _
    rcases hl.dvd_mul.mp hld with hlp|hld
    · have hh := ((Nat.dvd_prime hp).mp hlp).resolve_left hl.ne_one
      exact hpH (hh ▸ hlH)
    · have hh := sum_quotient_common_prime ha hp hpo hab hG.symm hl hld hlG
      exact hpH (hh ▸ hlH)
  have he' : (p*(a+b))*H=c^n := by rw [hH] at hfac; simpa [mul_assoc,mul_comm,mul_left_comm] using hfac
  have hnPD : p*(a+b)≠0 := mul_ne_zero hp.ne_zero hnD
  obtain ⟨s,hs⟩ := coprime_power_factor hn.ne' hnPD hnH hcop he'
  obtain ⟨R,hR⟩ := coprime_power_factor hn.ne' hnH hnPD hcop.symm (by rw [mul_comm]; exact he')
  have hpR : p∣R := hp.dvd_of_dvd_pow (by rw [←hR]; exact dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := hpR
  have hD : a+b=p^(n-1)*r^n := by
    rw [hr,mul_pow] at hR
    have hn' : n=(n-1)+1 := by omega
    have hpq : p^n=p*p^(n-1) := by conv_lhs => rw [hn',pow_succ']
    rw [hpq,mul_assoc] at hR
    exact Nat.eq_of_mul_eq_mul_left hp.pos hR
  have hC : c=p*r*s := by
    apply Nat.pow_left_injective hn.ne'
    change c^n=(p*r*s)^n
    rw [mul_pow,←hr,←hR,←hs,he']
  have hps : ¬p∣s := fun hh => hpH (by rw [hs]; exact dvd_pow hh hn.ne')
  have hs0 : 0<s := by
    by_contra! hz
    have hh : s=0 := by omega
    rw [hh,zero_pow hn.ne'] at hs
    exact hnH hs
  have hr0 : 0<r := by
    by_contra! hz
    have hh : r=0 := by omega
    rw [hh,zero_pow hn.ne',mul_zero] at hD
    exact hnD hD
  exact ⟨r,s,hr0,hs0,hps,hD,by rw [←hs,←hH]; exact hfac,hC⟩

/-- Cancel the repeated prime through a modulus coprime to it,
without any division within ZMod. -/
theorem modEq_cancel_unit_left {m p a b : ℕ} (hm : 0<m) (hp : p.Coprime m)
    (h : p*a ≡ p*b [MOD m]) : a ≡ b [MOD m] := by
  exact Nat.ModEq.cancel_left_of_coprime hp.symm.gcd_eq_one h

/-- Ramified quotient lifting. In contrast to 540, no assumption
l*(l−1)|p−1 is needed: it suffices that l−1|p−1 and l≠p.
This independently constrains the other base when p already divides
the singleton base. -/
theorem ramified_quotient_lift {l p b s k : ℕ}
    (hl : l.Prime) (hp : p.Prime) (hlp : l≠p) (hb : b.Coprime l)
    (hs : 0<s) (hbase : l-1∣p-1)
    (h : p*s^(l^k) ≡ p*b^(p-1) [MOD l^(k+1)]) :
    b^(p-1) ≡ 1 [MOD l^(k+1)] := by
  have hpl : p.Coprime l := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact hlp (((Nat.dvd_prime hl).mp hd).resolve_left hp.ne_one).symm
  have hm : 0<l^(k+1) := pow_pos hl.pos _
  have hunit := modEq_cancel_unit_left hm (hpl.pow_right _) h
  have hbmod : b^(p-1) ≡ 1 [MOD l] := by
    obtain ⟨u,hu⟩ := hbase
    rw [hu,pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hl hb).pow u
  have hsm : s^(l^k) ≡ 1 [MOD l] :=
    (Nat.ModEq.of_dvd (dvd_pow_self l (by omega)) hunit).trans hbmod
  have hfrob : s^(l^k) ≡ s [MOD l] := by
    letI : Fact l.Prime := ⟨hl⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ l).mp
    push_cast
    exact ZMod.pow_card_pow (s:ZMod l)
  have hsmod : s ≡ 1 [MOD l] := hfrob.symm.trans hsm
  exact hunit.symm.trans (prime_power_lift_mod l s k hl.one_lt hs hsmod)

/-- Actual primitive ramified difference, singleton exponent l^k. -/
theorem ramified_difference_prime_power {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hlp : l≠p) (hk : 0<k)
    (hbase : l-1∣p-1) (hla : l∣a) (hpa : p∣a)
    (hab : a.Coprime b) (he : a^(l^k)+b^p=c^p) :
    b^(p-1) ≡ 1 [MOD l^(k+1)] := by
  have hn : 0<l^k := pow_pos hl.pos _
  have hb0 : b.Coprime l := by
    apply Nat.Coprime.symm
    rw [hl.coprime_iff_not_dvd]
    intro h
    have hg := Nat.dvd_gcd hla h
    rw [hab.gcd_eq_one] at hg
    exact hl.not_dvd_one hg
  have hEq := congrArg (fun t : ℕ => t%l) he
  rw [Nat.add_mod,Nat.pow_mod a (l^k),Nat.dvd_iff_mod_eq_zero.mp hla,
    zero_pow hn.ne',Nat.zero_mod,zero_add,Nat.mod_mod] at hEq
  have hBC : b^p ≡ c^p [MOD l] := hEq
  have hbmod := power_prime_mod_identity (a:=b) hl hp.pos hbase
  have hcmod := power_prime_mod_identity (a:=c) hl hp.pos hbase
  have hbc : b ≡ c [MOD l] := (hbmod.symm.trans hBC).trans hcmod
  obtain ⟨r,s,_,hs,_,_,hc,hG,_⟩ := difference_ramified_split hp hpo hn ha hb hab hpa he
  have hble : b≤c := by omega
  have hrd0 : l∣p^(l^k-1)*r^(l^k) := by
    have hd := (Nat.modEq_iff_dvd' hble).mp hbc
    rw [hc,Nat.add_sub_cancel_left] at hd
    exact hd
  have hr : l∣r := by
    rcases hl.dvd_mul.mp hrd0 with hP|hR
    · have hP' := hl.dvd_of_dvd_pow hP
      exact False.elim (hlp (((Nat.dvd_prime hp).mp hP').resolve_left hl.ne_one))
    · exact hl.dvd_of_dvd_pow hR
  obtain ⟨u,hu⟩ := hr
  have hsum : l^(k+1)∣p^(l^k-1)*r^(l^k) := by
    rw [hu,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow l
      (successor_le_prime_power l k hl.one_lt hk)) _) _
  have hcb : c ≡ b [MOD l^(k+1)] := by
    rw [hc,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hsum,add_zero,Nat.mod_mod]
  have h := geometricDifference_mod hcb (p-1)
  rw [show p-1+1=p by have := hp.one_lt; omega,hG] at h
  exact ramified_quotient_lift hl hp hlp hb0 hs hbase h

/-- Actual primitive ramified sum, singleton output exponent l^k. -/
theorem ramified_sum_prime_power {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hlp : l≠p) (hk : 0<k) (hbase : l-1∣p-1)
    (hlc : l∣c) (hpc : p∣c) (hab : a.Coprime b) (he : a^p+b^p=c^(l^k)) :
    a^(p-1) ≡ 1 [MOD l^(k+1)] := by
  have hn : 0<l^k := pow_pos hl.pos _
  have hA := power_prime_mod_identity (a:=a) hl hp.pos hbase
  have hB := power_prime_mod_identity (a:=b) hl hp.pos hbase
  have hsum := hA.add hB
  rw [he] at hsum
  change c^(l^k)%l=(a+b)%l at hsum
  rw [Nat.pow_mod c (l^k),Nat.dvd_iff_mod_eq_zero.mp hlc,zero_pow hn.ne'] at hsum
  have hsumd : l∣a+b := Nat.dvd_iff_mod_eq_zero.mpr (by simpa using hsum.symm)
  have hao : a.Coprime l := by
    apply Nat.Coprime.symm
    rw [hl.coprime_iff_not_dvd]
    intro h
    have hb0 : l∣b := by
      have hsub := Nat.dvd_sub hsumd h
      simpa using hsub
    have hg := Nat.dvd_gcd h hb0
    rw [hab.gcd_eq_one] at hg
    exact hl.not_dvd_one hg
  obtain ⟨r,s,_,hs,_,hr,hH,_⟩ := sum_ramified_power_split ha hb hc hp hpo hn hab hpc he
  rw [hr] at hsumd
  have hrd : l∣r := by
    rcases hl.dvd_mul.mp hsumd with hP|hR
    · have hP' := hl.dvd_of_dvd_pow hP
      exact False.elim (hlp (((Nat.dvd_prime hp).mp hP').resolve_left hl.ne_one))
    · exact hl.dvd_of_dvd_pow hR
  obtain ⟨u,hu⟩ := hrd
  have hsum' : l^(k+1)∣a+b := by
    rw [hr,hu,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow l
      (successor_le_prime_power l k hl.one_lt hk)) _) _
  have hG := sum_power_quotient_mod (s:=p*s^(l^k)) (n:=1) ha hpo
    (by simpa only [pow_one] using hH.trans he.symm) hsum'
  rw [pow_one] at hG
  exact ramified_quotient_lift hl hp hlp hao hs hbase hG


/-- Exact valuation compression of the ramified residual for an odd
prime l. The cofactor (p−1)/(l−1) remains explicit, and the b=1
degenerate case is handled separately by the original congruence. -/
theorem ramified_residue_valuation {l p b k : ℕ}
    (hl : l.Prime) (hlo : Odd l) (hp : 1<p) (hb : 1<b)
    (hcop : b.Coprime l) (hbase : l-1∣p-1)
    (h : b^(p-1) ≡ 1 [MOD l^(k+1)]) :
    k+1 ≤ padicValNat l (b^(l-1)-1) + padicValNat l ((p-1)/(l-1)) := by
  letI : Fact l.Prime := ⟨hl⟩
  have hl0 : 0<l-1 := by have := hl.one_lt; omega
  have hA : 1<b^(l-1) := one_lt_pow₀ hb hl0.ne'
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hl hcop
  have hAd : l∣b^(l-1)-1 := (Nat.modEq_iff_dvd' hA.le).mp hF.symm
  have hAn : ¬ l∣b^(l-1) := by
    intro hd
    have hbd := hl.dvd_of_dvd_pow hd
    have hg := Nat.dvd_gcd hbd (dvd_refl l)
    rw [hcop.gcd_eq_one] at hg
    exact hl.not_dvd_one hg
  obtain ⟨u,hu⟩ := hbase
  have hu0 : u≠0 := by
    intro hz
    rw [hz,mul_zero] at hu
    omega
  have hB : 1<(b^(l-1))^u := one_lt_pow₀ hA hu0
  have hD : l^(k+1)∣(b^(l-1))^u-1 := by
    have hh := h
    rw [hu,pow_mul] at hh
    exact (Nat.modEq_iff_dvd' hB.le).mp hh.symm
  have hval := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hB)).mp hD
  have hLTE := padicValNat.pow_sub_pow hlo hA hAd hAn hu0
  simp only [one_pow] at hLTE
  rw [hu,mul_comm (l-1) u,Nat.mul_div_cancel _ hl0]
  omega

#print axioms sum_ramified_power_split
#print axioms modEq_cancel_unit_left
#print axioms ramified_quotient_lift
#print axioms ramified_difference_prime_power
#print axioms ramified_sum_prime_power
#print axioms ramified_residue_valuation
end ATK.BealPrimePowerRamified
