import ATK.BealSignedRatioOrder20261231
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.LinearCombination
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators
open Finset
-- The next four historical lemmas and the private helper are replayed from
-- BealOddPrimeSumChannel20261231 and BealOddSumRamifiedSupport20261231 to
-- avoid importing unrelated terminal proof families.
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

private theorem two_pow_gt_succ (k : ℕ) (hk : 2≤k) : k+1<2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2≤k
    · have hh := ih h
      rw [pow_succ]
      omega
    · have hk' : k=1 := by omega
      subst k
      decide

theorem odd_sum_quotient_gt_prime {A B p Q : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hp : p.Prime) (ho : Odd p)
    (he : (A+B)*Q=A^p+B^p) : p<Q := by
  have hp3 : 3≤p := by
    have hp2 := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hn' : p=n+1 := hn
  have hn2 : 2≤n := by omega
  have h2 : p<2^n := by rw [hn']; exact two_pow_gt_succ n hn2
  have hA : A*2^n≤A^p := by
    rw [hn',pow_succ,mul_comm A (2^n)]
    exact Nat.mul_le_mul_right A (Nat.pow_le_pow_left ha n)
  have hB : B*2^n≤B^p := by
    rw [hn',pow_succ,mul_comm B (2^n)]
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_left hb n)
  have hh : (A+B)*2^n≤(A+B)*Q := by
    rw [add_mul,he];exact Nat.add_le_add hA hB
  have hle : 2^n≤Q := Nat.le_of_mul_le_mul_left hh (by omega)
  omega

theorem ramified_odd_sum_quotient_valuation {A B p Q : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hab : A.Coprime B) (hp : p.Prime) (ho : Odd p)
    (he : (A+B)*Q=A^p+B^p) (hpd : p∣A+B) :
    padicValNat p Q=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpA : ¬p∣A := by
    intro h
    have hpB : p∣B := by simpa using Nat.dvd_sub hpd h
    have hd := Nat.dvd_gcd h hpB
    rw [hab.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hQ := odd_sum_quotient_gt_prime ha hb hp ho he
  have hv := padicValNat.pow_add_pow ho hpd hpA ho
  rw [←he,padicValNat.mul (by omega) (by omega),padicValNat_self] at hv
  omega

theorem odd_sum_prime_fresh_divisor {A B p Q : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hab : A.Coprime B) (hp : p.Prime) (ho : Odd p)
    (he : (A+B)*Q=A^p+B^p) :
    ∃ r : ℕ, r.Prime ∧ r∣Q ∧ ¬r∣A+B := by
  have hQ := odd_sum_quotient_gt_prime ha hb hp ho he
  have hp2 := hp.two_le
  by_contra! hn
  have huniq : ∀ {r}, r.Prime → r∣Q → r=p := fun hr hrQ =>
    sum_quotient_common_prime (by omega) hp ho hab he hr (hn _ hr hrQ) hrQ
  have hqpow := Nat.eq_prime_pow_of_unique_prime_dvd (show Q≠0 by omega) huniq
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (show Q≠1 by omega)
  have hrp := huniq hr hrQ
  have hpd : p∣A+B := hrp ▸ hn r hr hrQ
  have hv := ramified_odd_sum_quotient_valuation ha hb hab hp ho he hpd
  letI : Fact p.Prime := ⟨hp⟩
  rw [hqpow,padicValNat.prime_pow] at hv
  have h : Q=p := by rw [hqpow,hv,pow_one]
  omega

/-- Every odd prime power of a common odd additive order gives a distinct
channel labelled by the signed ratio of the original bases. -/
theorem actual_signed_prime_power_channel {A B g m : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hab : A.Coprime B)
    (hg : Odd g) (hm : m∣g) (hmo : Odd m) (hmp : IsPrimePow m) :
    ∃ r : ℕ, ∃ hr : r.Prime, r∣A^g+B^g ∧ m∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((A:ZMod r)/(-(B:ZMod r)))=m) := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff m).mp hmp
  have hpodd : Odd p := hp.odd_of_ne_two (by
    intro h
    have h2m : 2∣m := by rw [←hpk,h];exact dvd_pow_self 2 hk.ne'
    exact hmo.not_two_dvd_nat h2m)
  let j := k-1
  have hjk : j+1=k := by dsimp[j];omega
  have hold : Odd (p^j) := hpodd.pow
  let A' := A^(p^j)
  let B' := B^(p^j)
  have ha' : 2≤A' := ha.trans (by simpa [A'] using Nat.pow_le_pow_right (show 0<A by omega) (show 1≤p^j from pow_pos hp.pos _))
  have hb' : 2≤B' := hb.trans (by simpa [B'] using Nat.pow_le_pow_right (show 0<B by omega) (show 1≤p^j from pow_pos hp.pos _))
  obtain ⟨Q,hQ⟩ := hpodd.nat_add_dvd_pow_add_pow (x:=A') (y:=B')
  obtain ⟨r,hr,hrQ,hrnot⟩ := odd_sum_prime_fresh_divisor ha' hb' ((hab.pow_left _).pow_right _) hp hpodd hQ.symm
  have heq : A'^p+B'^p=A^m+B^m := by
    dsimp[A',B']
    rw [←pow_mul,←pow_mul,←pow_succ,hjk,hpk]
  have hrm : r∣A^m+B^m := by
    rw [←heq,hQ]
    exact dvd_mul_of_dvd_right hrQ _
  letI : Fact r.Prime := ⟨hr⟩
  have hord := fresh_signed_ratio_order hp hpodd hr hQ.symm hrQ hrnot
  change orderOf (((A^(p^j):ℕ):ZMod r)/(-((B^(p^j):ℕ):ZMod r)))=p at hord
  push_cast at hord
  rw [←hold.neg_pow,←div_pow] at hord
  have horder : orderOf ((A:ZMod r)/(-(B:ZMod r)))=p^(j+1) := by
    letI : Fact p.Prime := ⟨hp⟩
    apply orderOf_eq_prime_pow
    · intro h
      rw [h,orderOf_one] at hord
      exact hp.ne_one hord.symm
    · rw [pow_succ,pow_mul]
      calc
        (((A:ZMod r)/(-(B:ZMod r)))^(p^j))^p = (((A:ZMod r)/(-(B:ZMod r)))^(p^j))^(orderOf (((A:ZMod r)/(-(B:ZMod r)))^(p^j))) := congrArg (fun n : ℕ => (((A:ZMod r)/(-(B:ZMod r)))^(p^j))^n) hord.symm
        _ = 1 := pow_orderOf_eq_one _
  rw [hjk,hpk] at horder
  have hn : ((A:ZMod r)/(-(B:ZMod r)))≠0 := by
    intro h
    rw [h,orderOf_zero] at horder
    have hm0 : 0<m := by rw [←hpk]; exact pow_pos hp.pos _
    omega
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [horder] at hd
  exact ⟨r,hr,dvd_trans hrm (odd_power_sum_dvd hm hg),hd,horder⟩

#print axioms actual_signed_prime_power_channel
end ATK.BealSignedSumSpectrum
