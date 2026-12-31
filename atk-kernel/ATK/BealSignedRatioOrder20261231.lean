import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Algebra.Ring.Parity
namespace ATK.BealSignedSumSpectrum
/-- A fresh prime of an odd additive quotient retains the exact signed order,
including the ramified-stage case in the producer of freshness. -/
theorem fresh_signed_ratio_order {A B p Q r : ℕ}
    (hp : p.Prime) (ho : Odd p) (hr : r.Prime)
    (he : (A+B)*Q=A^p+B^p) (hrQ : r∣Q) (hrnot : ¬r∣A+B) :
    letI : Fact r.Prime := ⟨hr⟩
    orderOf ((A:ZMod r)/(-(B:ZMod r)))=p := by
  letI : Fact r.Prime := ⟨hr⟩
  have hZ := congrArg (fun n : ℕ => (n:ZMod r)) he
  push_cast at hZ
  rw [(ZMod.natCast_eq_zero_iff Q r).mpr hrQ,mul_zero] at hZ
  have hbz : (B:ZMod r) ≠ 0 := by
    intro hbz
    rw [hbz,zero_pow hp.ne_zero,add_zero] at hZ
    have haz : (A:ZMod r)=0 := eq_zero_of_pow_eq_zero hZ.symm
    apply hrnot
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [haz,hbz]
  let u : ZMod r := (A:ZMod r)/(-(B:ZMod r))
  have hneg : (-(B:ZMod r)) ≠ 0 := neg_ne_zero.mpr hbz
  have hu : u^p=1 := by
    unfold u
    rw [div_pow,ho.neg_pow]
    apply (div_eq_iff (neg_ne_zero.mpr (pow_ne_zero _ hbz))).mpr
    linear_combination -hZ
  have hu1 : u≠1 := by
    intro h
    have hh := (div_eq_iff hneg).mp h
    rw [one_mul] at hh
    apply hrnot
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination hh
  exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hu)).resolve_left
    (fun h => hu1 (orderOf_eq_one_iff.mp h))

theorem odd_power_sum_dvd {A B m g : ℕ} (hm : m∣g) (hg : Odd g) :
    A^m+B^m ∣ A^g+B^g := by
  obtain ⟨k,rfl⟩ := hm
  have hk : Odd k := by
    rw [Nat.odd_mul] at hg
    exact hg.2
  rw [pow_mul,pow_mul]
  exact hk.nat_add_dvd_pow_add_pow (A^m) (B^m)

#print axioms fresh_signed_ratio_order
#print axioms odd_power_sum_dvd
end ATK.BealSignedSumSpectrum
