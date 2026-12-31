import ATK.BealPrimePowerSumSector20261231
import Mathlib.Tactic.IntervalCases
namespace ATK.BealOutputSignatureLight
-- Replayed exact earlier square-prime support, no new mathematical claim.
private theorem square_mod_four (n : ℕ) : n^2%4=n%2 := by
  rw [Nat.pow_mod,←Nat.mod_mod_of_dvd n (by decide : 2∣4)]
  have h := Nat.mod_lt n (by decide : 0<4)
  interval_cases n%4 <;> decide

/-- Every coprime sum of two squares >2 has an odd prime factor. -/
theorem odd_prime_of_coprime_sum_squares {b c : ℕ} (hcop : b.Coprime c)
    (hgt : 2<b^2+c^2) : ∃ l : ℕ, l.Prime ∧ 2<l ∧ l∣b^2+c^2 := by
  let G := b^2+c^2
  have hn4 : ¬4∣G := by
    intro h
    have hmod : G%4=0 := Nat.dvd_iff_mod_eq_zero.mp h
    dsimp [G] at hmod
    rw [Nat.add_mod,square_mod_four,square_mod_four] at hmod
    have hb : 2∣b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hc : 2∣c := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hg := Nat.dvd_gcd hb hc
    rw [hcop.gcd_eq_one] at hg
    exact (by decide : ¬2∣(1:ℕ)) hg
  by_cases h2 : 2∣G
  · obtain ⟨d,hd⟩ := h2
    have hd1 : d≠1 := by
      intro h
      rw [h,mul_one] at hd
      omega
    have hd2 : ¬2∣d := by
      intro hh
      obtain ⟨r,hr⟩ := hh
      apply hn4
      exact ⟨r,by rw [hd,hr]; ring⟩
    obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hd1
    have hl2 : 2<l := by
      have hh := hl.two_le
      by_contra! h
      have hEq : l=2 := by omega
      exact hd2 (hEq ▸ hld)
    exact ⟨l,hl,hl2,by change l∣G; rw [hd]; exact dvd_mul_of_dvd_right hld _⟩
  · obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd (show G≠1 by omega)
    have hl2 : 2<l := by
      have hh := hl.two_le
      by_contra! h
      have hEq : l=2 := by omega
      exact h2 (hEq ▸ hld)
    exact ⟨l,hl,hl2,hld⟩

/-- Direct exact power ratio at an odd prime dividing the output. -/
theorem actual_output_two_power_modulus {a b c x y z l k : ℕ}
    (hl : l.Prime) (hl2 : 2<l) (hlc : l∣c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hkx : 2^k∣x) (hky : 2^k∣y) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) : 2^(k+1)∣l-1 := by
  letI : Fact l.Prime := ⟨hl⟩
  letI : Fact (2<l) := ⟨hl2⟩
  have hcz : (c:ZMod l)=0 := (ZMod.natCast_eq_zero_iff c l).mpr hlc
  have heZ := congrArg (fun n : ℕ => (n:ZMod l)) he
  push_cast at heZ
  rw [hcz,zero_pow hz.ne'] at heZ
  have hbz : (b:ZMod l)≠0 := by
    intro h
    have hh := heZ
    rw [h,zero_pow hy.ne',add_zero] at hh
    have haz : (a:ZMod l)=0 := eq_zero_of_pow_eq_zero hh
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a l).mp haz)
      ((ZMod.natCast_eq_zero_iff b l).mp h)
    rw [hab.gcd_eq_one] at hd
    exact hl.not_dvd_one hd
  let A := (a:ZMod l)^(x/2^k)
  let B := (b:ZMod l)^(y/2^k)
  have hB : B≠0 := pow_ne_zero _ hbz
  have he' : A^(2^k)+B^(2^k)=0 := by
    dsimp[A,B]
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hkx,Nat.div_mul_cancel hky]
    exact heZ
  let t := A/B
  have ht : t^(2^k) = -1 := by
    dsimp[t]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hB)).mpr
    linear_combination he'
  have ht0 : t≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at ht
    exact neg_ne_zero.mpr one_ne_zero ht.symm
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hord : orderOf t = 2^(k+1) := by
    apply orderOf_eq_prime_pow
    · intro h
      exact ZMod.neg_one_ne_one (ht.symm.trans h)
    · rw [pow_succ,pow_mul,ht]
      ring
  rw [←hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht0)
end ATK.BealOutputSignatureLight
namespace ATK.BealSignedSumSpectrum
open ATK.BealOutputSignatureLight

/-- Complete common-order signature of a prime-power output with
nonunit primitive summands. All possible odd factors are excluded; the
remaining 2-primary modulus is retained exactly. -/
theorem actual_prime_power_output_signature
    {a b c x y z l s : ℕ} (ha : 2≤a) (hb : 2≤b)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : c=l^s) (hl : l.Prime) (hs : 0<s)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    ∃ k : ℕ, Nat.gcd x y=2^k ∧
      (0<k → 2<l ∧ 2^(k+1)∣l-1) := by
  obtain ⟨k,hk⟩|⟨p,hp,hpg,hpo⟩ := (Nat.gcd x y).eq_two_pow_or_exists_odd_prime_and_dvd
  · refine ⟨k,hk,?_⟩
    intro hk0
    have h2g : 2∣Nat.gcd x y := by rw [hk]; exact dvd_pow_self _ hk0.ne'
    have h2x := dvd_trans h2g (Nat.gcd_dvd_left x y)
    have h2y := dvd_trans h2g (Nat.gcd_dvd_right x y)
    obtain ⟨u,hu⟩ := h2x
    obtain ⟨v,hv⟩ := h2y
    have hu0 : 0<u := by
      by_contra! h
      have hh : u=0 := by omega
      rw [hh,mul_zero] at hu
      omega
    have hv0 : 0<v := by
      by_contra! h
      have hh : v=0 := by omega
      rw [hh,mul_zero] at hv
      omega
    have hA : 2≤a^u := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤u by omega))
    have hB : 2≤b^v := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤v by omega))
    have hEq : (a^u)^2+(b^v)^2=c^z := by
      rw [←pow_mul,←pow_mul,mul_comm u 2,mul_comm v 2,←hu,←hv]
      exact he
    have hgt : 2<(a^u)^2+(b^v)^2 := by nlinarith
    obtain ⟨r,hr,hr2,hrD⟩ := odd_prime_of_coprime_sum_squares
      ((hab.pow_left _).pow_right _) hgt
    rw [hEq] at hrD
    have hrc := hr.dvd_of_dvd_pow hrD
    have hrl := prime_divisor_prime_power_eq hr hl (hc ▸ hrc)
    have hl2 : 2<l := hrl ▸ hr2
    have hkg : 2^k∣Nat.gcd x y := by rw [hk]
    have hlc : l∣c := by rw [hc]; exact dvd_pow_self _ hs.ne'
    exact ⟨hl2,actual_output_two_power_modulus hl hl2 hlc hx hy hz
      (dvd_trans hkg (Nat.gcd_dvd_left x y)) (dvd_trans hkg (Nat.gcd_dvd_right x y)) hab he⟩
  · exact False.elim (actual_prime_power_output_common_odd_exclusion ha hb hx hy hz hc hl hp hpo
      (dvd_trans hpg (Nat.gcd_dvd_left x y)) (dvd_trans hpg (Nat.gcd_dvd_right x y)) hab he)

#print axioms actual_prime_power_output_signature
end ATK.BealSignedSumSpectrum

namespace ATK.BealSignedSumSpectrum

/-- Pure dyadic output cannot have any nontrivial common summand order. -/
theorem actual_dyadic_output_coprime_exponents
    {a b c x y z s : ℕ} (ha : 2≤a) (hb : 2≤b)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : c=2^s) (hs : 0<s)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    x.Coprime y := by
  obtain ⟨k,hk,hmod⟩ := actual_prime_power_output_signature ha hb hx hy hz hc
    (by decide : Nat.Prime 2) hs hab he
  have hk0 : k=0 := by
    by_contra! h
    have hh := hmod (by omega : 0<k)
    omega
  exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [hk,hk0,pow_zero])

#print axioms actual_dyadic_output_coprime_exponents
end ATK.BealSignedSumSpectrum
