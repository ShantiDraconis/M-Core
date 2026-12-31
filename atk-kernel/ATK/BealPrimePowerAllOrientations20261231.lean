import ATK.BealPrimePowerLift20261231

namespace ATK.BealPrimePowerAllOrientations
open ATK.BealFermatDescent ATK.BealOddPrimeFactor ATK.BealDyadicSumRamification ATK.BealPrimePowerLift

/-- General singleton-prime hierarchy for a difference orientation.
If p already belongs to the first l(l−1) residue class, the actual
unramified equation forces every next prime-power layer dictated by
the singleton exponent l^k. -/
theorem prime_power_difference_unramified_lift {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hl : l.Prime) (hk : 0<k)
    (hbase : l*(l-1)∣p-1) (hla : l∣a) (hab : a.Coprime b)
    (hpa : ¬p∣a) (he : a^(l^k)+b^p=c^p) :
    l^(k+1)*(l-1)∣p-1 := by
  have hn : l^k≠0 := pow_ne_zero _ hl.ne_zero
  have hbase' : l-1∣p-1 := dvd_trans (dvd_mul_left (l-1) l) hbase
  have hb0 : b.Coprime l := by
    apply Nat.Coprime.symm
    rw [hl.coprime_iff_not_dvd]
    intro h
    have hg := Nat.dvd_gcd hla h
    rw [hab.gcd_eq_one] at hg
    exact hl.not_dvd_one hg
  have hA : a^(l^k) ≡ 0 [MOD l] := by
    change a^(l^k)%l=0%l
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp hla,zero_pow hn,Nat.zero_mod]
  have hEq := congrArg (fun t : ℕ => t%l) he
  rw [Nat.add_mod,Nat.pow_mod a (l^k),Nat.dvd_iff_mod_eq_zero.mp hla,zero_pow hn,Nat.zero_mod,zero_add,Nat.mod_mod] at hEq
  have hBC : b^p ≡ c^p [MOD l] := hEq
  have hbmod := power_prime_mod_identity (a:=b) hl hp.pos hbase'
  have hcmod := power_prime_mod_identity (a:=c) hl hp.pos hbase'
  have hbc : b ≡ c [MOD l] := (hbmod.symm.trans hBC).trans hcmod
  obtain ⟨r,s,_,hs,_,hc,hG,_⟩ :=
    difference_unramified_split hp hn ha hb hab hpa he
  have hble : b≤c := by omega
  have hrd0 : l∣r^(l^k) := by
    have hd := (Nat.modEq_iff_dvd' hble).mp hbc
    rw [hc,Nat.add_sub_cancel_left] at hd
    exact hd
  have hrd : l∣r := hl.dvd_of_dvd_pow hrd0
  obtain ⟨u,hu⟩ := hrd
  have hsum : l^(k+1)∣r^(l^k) := by
    rw [hu,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow l (successor_le_prime_power l k hl.one_lt hk)) _
  have hcb : c ≡ b [MOD l^(k+1)] := by
    rw [hc,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hsum,add_zero,Nat.mod_mod]
  have h := geometricDifference_mod hcb (p-1)
  rw [show p-1+1=p by have := hp.one_lt; omega,hG] at h
  exact prime_power_multiplier_inverse hl hp.one_lt.le hb0 hs hbase h

/-- Sum orientation of the identical prime-power restriction, using
the exact signed geometric quotient from the unramified split. -/
theorem prime_power_sum_unramified_lift {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hk : 0<k) (hbase : l*(l-1)∣p-1) (hlc : l∣c)
    (hab : a.Coprime b) (hpc : ¬p∣c) (he : a^p+b^p=c^(l^k)) :
    l^(k+1)*(l-1)∣p-1 := by
  have hn : l^k≠0 := pow_ne_zero _ hl.ne_zero
  have hbase' : l-1∣p-1 := dvd_trans (dvd_mul_left (l-1) l) hbase
  have hA := power_prime_mod_identity (a:=a) hl hp.pos hbase'
  have hB := power_prime_mod_identity (a:=b) hl hp.pos hbase'
  have hsum := hA.add hB
  rw [he] at hsum
  change c^(l^k)%l=(a+b)%l at hsum
  rw [Nat.pow_mod c (l^k),Nat.dvd_iff_mod_eq_zero.mp hlc,zero_pow hn] at hsum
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
  obtain ⟨r,s,hr,hs,_⟩ := sum_unramified_power_split ha hb hp hpo hn hab hpc he
  have hs0 : 0<s := by
    by_contra! h
    have hsN : s=0 := by omega
    have h' := hs.trans he.symm
    rw [hsN,zero_pow hn,mul_zero] at h'
    have := pow_pos ha p
    omega
  have hrd : l∣r := hl.dvd_of_dvd_pow (hr ▸ hsumd)
  obtain ⟨u,hu⟩ := hrd
  have hsum' : l^(k+1)∣a+b := by
    rw [hr,hu,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow l (successor_le_prime_power l k hl.one_lt hk)) _
  have hG := sum_power_quotient_mod ha hpo (hs.trans he.symm) hsum'
  exact prime_power_multiplier_inverse hl hp.one_lt.le hao hs0 hbase hG

/-- Contrapositives are unconditional necessary divisibility gates. -/
theorem prime_power_difference_forces_ramification {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hl : l.Prime) (hk : 0<k)
    (hbase : l*(l-1)∣p-1) (hfail : ¬l^(k+1)*(l-1)∣p-1)
    (hla : l∣a) (hab : a.Coprime b) (he : a^(l^k)+b^p=c^p) : p∣a := by
  by_contra hpa
  exact hfail (prime_power_difference_unramified_lift ha hb hp hl hk hbase hla hab hpa he)

theorem prime_power_sum_forces_ramification {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hk : 0<k) (hbase : l*(l-1)∣p-1)
    (hfail : ¬l^(k+1)*(l-1)∣p-1) (hlc : l∣c)
    (hab : a.Coprime b) (he : a^p+b^p=c^(l^k)) : p∣c := by
  by_contra hpc
  exact hfail (prime_power_sum_unramified_lift ha hb hp hpo hl hk hbase hlc hab hpc he)

/-- A new actual Q6 specialization, with singleton prime 5 and repeated
prime 41. No external generalized Fermat theorem is used. -/
theorem five_fortyone_inputs {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha5 : 5∣a) (hab : a.Coprime b)
    (he : a^5+b^41=c^41) : 41∣a := by
  exact prime_power_difference_forces_ramification (l:=5) (k:=1)
    ha hb (by decide) (by decide) (by decide) (by decide) (by decide) ha5 hab he

theorem five_fortyone_output {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (hc5 : 5∣c) (hab : a.Coprime b)
    (he : a^41+b^41=c^5) : 41∣c := by
  exact prime_power_sum_forces_ramification (l:=5) (k:=1)
    ha hb (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hc5 hab he

#print axioms prime_power_difference_unramified_lift
#print axioms prime_power_sum_unramified_lift
#print axioms prime_power_difference_forces_ramification
#print axioms prime_power_sum_forces_ramification
#print axioms five_fortyone_inputs
#print axioms five_fortyone_output
end ATK.BealPrimePowerAllOrientations
