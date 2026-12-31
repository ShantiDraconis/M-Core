import ATK.BealQ6CubicRamification20261231
import Mathlib.Algebra.Ring.GeomSum

namespace ATK.BealQ6CubicSumRamification
open scoped BigOperators
open Finset ATK.BealOddPrimeFactor ATK.BealQ6CubicRamification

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

/-- Genuine primitive sum, exact cubic factorization with no conjectural input. -/
theorem sum_unramified_cubic_split {a b c p : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hab : a.Coprime b) (hpc : ¬p∣c) (he : a^p+b^p=c^3) :
    ∃ r s : ℕ, a+b=r^3 ∧ (a+b)*s^3=c^3 := by
  obtain ⟨G,hG⟩ := hpo.nat_add_dvd_pow_add_pow (x:=a) (y:=b)
  have hG0 : G≠0 := by
    intro h
    rw [h,mul_zero] at hG
    have := pow_pos ha p
    omega
  have hfac : (a+b)*G=c^3 := hG.symm.trans he
  have hcop : (a+b).Coprime G := by
    apply Nat.coprime_of_dvd
    intro l hl hls hlG
    have hEq := sum_quotient_common_prime ha hp hpo hab hG.symm hl hls hlG
    subst l
    apply hpc
    apply hp.dvd_of_dvd_pow (n:=3)
    rw [←hfac]
    exact dvd_mul_of_dvd_left hls _
  obtain ⟨r,hr⟩ := coprime_power_factor (by decide : 3≠0)
    hG0 (by omega : a+b≠0) hcop.symm (by rw [mul_comm]; exact hfac)
  obtain ⟨s,hs⟩ := coprime_power_factor (by decide : 3≠0)
    (by omega : a+b≠0) hG0 hcop hfac
  exact ⟨r,s,hr,by rw [←hs];exact hfac⟩

/-- Q6 with cubic output: if p ≡ 1 mod6 and 3 divides c, an
unramified primitive solution requires p ≡ 1 mod9. -/
theorem q6_sum_cubic_unramified_mod_nine {a b c p : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hp6 : p%6=1)
    (hc3 : 3∣c) (hab : a.Coprime b) (hpc : ¬p∣c)
    (he : a^p+b^p=c^3) : p%9=1 := by
  have hpodd : Odd p := ⟨p/2,by omega⟩
  have ha3 : ¬3∣a := by
    intro h
    have he3 := congrArg (fun n : ℕ => n%3) he
    rw [Nat.add_mod,Nat.pow_mod a p,Nat.dvd_iff_mod_eq_zero.mp h,
      Nat.pow_mod c 3,Nat.dvd_iff_mod_eq_zero.mp hc3,zero_pow hp.ne_zero] at he3
    norm_num at he3
    have hbpow : 3∣b^p := Nat.dvd_iff_mod_eq_zero.mpr he3
    have hb3 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hbpow
    have hg := Nat.dvd_gcd h hb3
    rw [hab.gcd_eq_one] at hg
    norm_num at hg
  obtain ⟨r,s,hr,hs⟩ := sum_unramified_cubic_split ha hb hp hpodd hab hpc he
  have hsum3 : 3∣a+b := by
    have hp3a := odd_pow_mod_three a p (by omega)
    have hp3b := odd_pow_mod_three b p (by omega)
    have hh := hp3a.add hp3b
    rw [he] at hh
    change c^3%3=(a+b)%3 at hh
    rw [Nat.pow_mod c 3,Nat.dvd_iff_mod_eq_zero.mp hc3] at hh
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa using hh.symm)
  have hr3 : 3∣r := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hr ▸ hsum3)
  have hsum9 : 9∣a+b := by
    rw [hr]
    exact dvd_trans (by decide : 9∣3^3) (pow_dvd_pow_of_dvd hr3 3)
  have hgeo := geom_sum₂_mul (a:ℤ) (-(b:ℤ)) p
  rw [hpodd.neg_pow] at hgeo
  have heI := congrArg (fun n : ℕ => (n:ℤ)) (hs.trans he.symm)
  push_cast at heI
  have hEq : (s:ℤ)^3 = ∑ i ∈ range p, (a:ℤ)^i * (-(b:ℤ))^(p-1-i) := by
    apply (mul_right_inj' (show (a:ℤ)+(b:ℤ) ≠ 0 by positivity)).mp
    linear_combination heI - hgeo
  have hZ := congrArg (fun n : ℤ => (n : ZMod 9)) hEq
  push_cast at hZ
  have hAB : (a:ZMod 9)+(b:ZMod 9)=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a+b) 9).mpr hsum9
  have hneg : -(b:ZMod 9)=(a:ZMod 9) := by linear_combination -hAB
  rw [hneg,geom_sum₂_self] at hZ
  have hAp : a^(p-1) ≡ 1 [MOD 9] := by
    rw [show p-1=6*(p/6) by omega,pow_mul]
    simpa using (unit_sixth_mod_nine a ha3).pow (p/6)
  have hApZ : (a:ZMod 9)^(p-1)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (a^(p-1)) 1 9).mpr hAp
  rw [hApZ,mul_one] at hZ
  have hh : s^3 ≡ p [MOD 9] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 9).mp
    exact_mod_cast hZ
  change s^3%9=p%9 at hh
  rcases cube_mod_nine s with h|h|h <;> omega

theorem q6_sum_cubic_forces_ramification {a b c p : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hp6 : p%6=1)
    (hp9 : p%9=4 ∨ p%9=7) (hc3 : 3∣c) (hab : a.Coprime b)
    (he : a^p+b^p=c^3) : p∣c := by
  by_contra hpc
  have h := q6_sum_cubic_unramified_mod_nine ha hb hp hp6 hc3 hab hpc he
  omega

#print axioms sum_unramified_cubic_split
#print axioms q6_sum_cubic_unramified_mod_nine
#print axioms q6_sum_cubic_forces_ramification
end ATK.BealQ6CubicSumRamification
