import ATK.BealGeneralDyadicRamification20261231
import Mathlib.Algebra.Ring.GeomSum

namespace ATK.BealDyadicSumRamification
open scoped BigOperators
open Finset ATK.BealOddPrimeFactor ATK.BealOddDyadicBootstrap ATK.BealGeneralDyadicRamification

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

/-- Exact power factorization in every primitive unramified sum, with
the original whole exponent n retained. -/
theorem sum_unramified_power_split {a b c p n : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p) (hn : n≠0)
    (hab : a.Coprime b) (hpc : ¬p∣c) (he : a^p+b^p=c^n) :
    ∃ r s : ℕ, a+b=r^n ∧ (a+b)*s^n=c^n ∧ c=r*s := by
  obtain ⟨G,hG⟩ := hpo.nat_add_dvd_pow_add_pow (x:=a) (y:=b)
  have hG0 : G≠0 := by
    intro h
    rw [h,mul_zero] at hG
    have := pow_pos ha p
    omega
  have hfac : (a+b)*G=c^n := hG.symm.trans he
  have hcop : (a+b).Coprime G := by
    apply Nat.coprime_of_dvd
    intro l hl hls hlG
    have hEq := sum_quotient_common_prime ha hp hpo hab hG.symm hl hls hlG
    subst l
    apply hpc
    apply hp.dvd_of_dvd_pow (n:=n)
    rw [←hfac]
    exact dvd_mul_of_dvd_left hls _
  obtain ⟨r,hr⟩ := coprime_power_factor hn
    hG0 (by omega : a+b≠0) hcop.symm (by rw [mul_comm]; exact hfac)
  obtain ⟨s,hs⟩ := coprime_power_factor hn (by omega : a+b≠0) hG0 hcop hfac
  have hs' : (a+b)*s^n=c^n := by rw [←hs]; exact hfac
  have hpow : (r*s)^n=c^n := by rw [mul_pow,←hr]; exact hs'
  have hc : c=r*s := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hlt := Nat.pow_lt_pow_left h hn
      omega
    · have hlt := Nat.pow_lt_pow_left h hn
      omega
  exact ⟨r,s,hr,hs',hc⟩

/-- Exact signed geometric quotient modulo any divisor of a+b;
no primality or field assumption on the modulus. -/
theorem sum_power_quotient_mod {a b p s n m : ℕ} (ha : 0<a) (hpo : Odd p)
    (h : (a+b)*s^n=a^p+b^p) (hm : m∣a+b) :
    s^n ≡ p*a^(p-1) [MOD m] := by
  have hgeo := geom_sum₂_mul (a:ℤ) (-(b:ℤ)) p
  rw [hpo.neg_pow] at hgeo
  have heI := congrArg (fun t : ℕ => (t:ℤ)) h
  push_cast at heI
  have hEq : (s:ℤ)^n = ∑ i ∈ range p, (a:ℤ)^i * (-(b:ℤ))^(p-1-i) := by
    apply (mul_right_inj' (show (a:ℤ)+(b:ℤ) ≠ 0 by positivity)).mp
    linear_combination heI - hgeo
  have hZ := congrArg (fun t : ℤ => (t : ZMod m)) hEq
  push_cast at hZ
  have hAB : (a:ZMod m)+(b:ZMod m)=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a+b) m).mpr hm
  have hneg : -(b:ZMod m)=(a:ZMod m) := by linear_combination -hAB
  rw [hneg,geom_sum₂_self] at hZ
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  exact_mod_cast hZ

/-- Even output in the actual primitive sum forces both equal-exponent
bases odd, with the exact parity retained. -/
theorem odd_inputs_of_even_power_output {a b c p n : ℕ} (hp : p≠0) (hn : n≠0)
    (hc2 : c%2=0) (hab : a.Coprime b) (he : a^p+b^p=c^n) :
    a%2=1 ∧ b%2=1 := by
  have hh := congrArg (fun t : ℕ => t%2) he
  rw [Nat.add_mod,Nat.pow_mod a p,Nat.pow_mod b p,Nat.pow_mod c n,hc2,zero_pow hn] at hh
  have hA : a%2=0 ∨ a%2=1 := by omega
  have hB : b%2=0 ∨ b%2=1 := by omega
  rcases hA with hA|hA <;> rcases hB with hB|hB
  · have hg := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hA) (Nat.dvd_iff_mod_eq_zero.mpr hB)
    rw [hab.gcd_eq_one] at hg
    norm_num at hg
  · rw [hA,hB,zero_pow hp,one_pow] at hh
    norm_num at hh
  · rw [hA,hB,zero_pow hp,one_pow] at hh
    norm_num at hh
  · exact ⟨hA,hB⟩

/-- The actual output of a primitive unramified sum retains a positive
dyadic factor and an odd complementary root. -/
theorem even_output_factor_parity {a b c p n : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p) (hn : n≠0)
    (hc2 : c%2=0) (hab : a.Coprime b) (hpc : ¬p∣c) (he : a^p+b^p=c^n) :
    ∃ r s : ℕ, a+b=r^n ∧ (a+b)*s^n=c^n ∧ c=r*s ∧ r%2=0 ∧ Odd s ∧ Odd a := by
  obtain ⟨ha2,hb2⟩ := odd_inputs_of_even_power_output hp.ne_zero hn hc2 hab he
  obtain ⟨r,s,hr,hs,hc⟩ := sum_unramified_power_split ha hb hp hpo hn hab hpc he
  have hsum2 : 2∣a+b := Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod,ha2,hb2])
  have hr2 : r%2=0 := Nat.dvd_iff_mod_eq_zero.mp
    ((by decide : Nat.Prime 2).dvd_of_dvd_pow (hr ▸ hsum2))
  have hmod := sum_power_quotient_mod ha hpo (hs.trans he.symm) hsum2
  have hp2 : p%2=1 := by obtain ⟨u,hu⟩ := hpo; omega
  have hs2 : s%2=1 := by
    by_contra hsN
    have h0 : s%2=0 := by omega
    change s^n%2=(p*a^(p-1))%2 at hmod
    rw [Nat.pow_mod s n,h0,zero_pow hn,Nat.mul_mod p (a^(p-1)),hp2,
      Nat.pow_mod a (p-1),ha2,one_pow] at hmod
    norm_num at hmod
  exact ⟨r,s,hr,hs,hc,hr2,⟨s/2,by omega⟩,⟨a/2,by omega⟩⟩

/-- Q4 singleton in the output: all dyadic exponents 2^k, k≥2,
force the repeated prime congruent to 1 modulo 2^(k+2) in the
unramified primitive even branch. -/
theorem dyadic_sum_unramified_prime_congruence {a b c p k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p) (hk : 2≤k)
    (hc2 : c%2=0) (hab : a.Coprime b) (hpc : ¬p∣c)
    (he : a^p+b^p=c^(2^k)) : 2^(k+2)∣p-1 := by
  have hn : (2:ℕ)^k≠0 := pow_ne_zero _ (by decide)
  obtain ⟨r,s,hr,hs,_,hr2,hso,hao⟩ := even_output_factor_parity ha hb hp hpo hn hc2 hab hpc he
  obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr hr2
  have hsum : 2^(k+2)∣a+b := by
    rw [hr,hu,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (two_power_ge_add_two k hk)) _
  have hG := sum_power_quotient_mod ha hpo (hs.trans he.symm) hsum
  have hsQ := odd_two_power_mod s hso (k-1)
  rw [show k-1+1=k by omega,show k-1+3=k+2 by omega] at hsQ
  exact odd_multiplier_dyadic_inverse hpo hao (hG.symm.trans hsQ)

/-- B8 square-output sector: even primitive unramified output forces
p ≡ 1 mod4, no assumption of Darmon–Merel. -/
theorem square_sum_unramified_prime_mod4 {a b c p : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hc2 : c%2=0) (hab : a.Coprime b) (hpc : ¬p∣c) (he : a^p+b^p=c^2) :
    4∣p-1 := by
  obtain ⟨r,s,hr,hs,_,hr2,hso,hao⟩ :=
    even_output_factor_parity ha hb hp hpo (by decide : 2≠0) hc2 hab hpc he
  obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr hr2
  have hsum : 4∣a+b := by rw [hr,hu]; exact ⟨u^2,by ring⟩
  have hG := sum_power_quotient_mod ha hpo (hs.trans he.symm) hsum
  have hsQ : s^2 ≡ 1 [MOD 4] :=
    Nat.ModEq.of_dvd (by decide : 4∣8) (odd_two_power_mod s hso 0)
  exact odd_multiplier_dyadic_inverse (k:=0) hpo hao (hG.symm.trans hsQ)

/-- B8 square-output branch at higher dyadic order: if 4 divides the
actual output and the exponent prime does not, p ≡ 1 mod8. -/
theorem square_sum_unramified_prime_mod8 {a b c p : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hc4 : 4∣c) (hab : a.Coprime b) (hpc : ¬p∣c) (he : a^p+b^p=c^2) :
    8∣p-1 := by
  have hc2 : c%2=0 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 2∣4).trans hc4)
  obtain ⟨r,s,hr,hs,hc,_,hso,hao⟩ :=
    even_output_factor_parity ha hb hp hpo (by decide : 2≠0) hc2 hab hpc he
  have hs2 : s%2=1 := by obtain ⟨u,hu⟩ := hso; omega
  have hr4 : 4∣r := by
    rw [hc,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod] at hc4
    rw [Nat.dvd_iff_mod_eq_zero]
    have hrs : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
    have hss : s%4=1 ∨ s%4=3 := by omega
    rcases hrs with hr|hr|hr|hr <;> rcases hss with hs|hs <;> simp_all
  obtain ⟨u,hu⟩ := hr4
  have hsum : 8∣a+b := by rw [hr,hu]; exact ⟨2*u^2,by ring⟩
  have hG := sum_power_quotient_mod ha hpo (hs.trans he.symm) hsum
  have hsQ : s^2 ≡ 1 [MOD 8] := odd_two_power_mod s hso 0
  exact odd_multiplier_dyadic_inverse (k:=1) hpo hao (hG.symm.trans hsQ)

#print axioms sum_unramified_power_split
#print axioms sum_power_quotient_mod
#print axioms odd_inputs_of_even_power_output
#print axioms even_output_factor_parity
#print axioms dyadic_sum_unramified_prime_congruence
#print axioms square_sum_unramified_prime_mod4
#print axioms square_sum_unramified_prime_mod8
end ATK.BealDyadicSumRamification
