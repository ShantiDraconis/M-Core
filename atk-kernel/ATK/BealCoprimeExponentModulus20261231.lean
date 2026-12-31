import ATK.BealCoprimeExponentResidue20261231
import Mathlib.Algebra.GroupWithZero.WithZero

namespace ATK.BealCoprimeExponentModulus
open ATK.BealReduction
open ATK.BealCoprimeExponentResidue

/-- The common-root identity works in units of every commutative ring,
not merely in a field. -/
theorem unit_common_root {R : Type*} [CommRing R] {a b : R}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (ha : IsUnit a) (hb : IsUnit b) (h : a^m=b^n) :
    ∃ t : R, IsUnit t ∧ a=t^n ∧ b=t^m := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  have he : u^m=v^n := by
    apply Units.ext
    simpa using h
  have hh : (u : WithZero Rˣ)^m=(v : WithZero Rˣ)^n := by
    simpa only [←WithZero.coe_pow] using congrArg (fun z : Rˣ => (z : WithZero Rˣ)) he
  obtain ⟨w,hw1,hw2⟩ := (pow_eq_pow_iff_of_coprime hcop).mp hh
  cases w using WithZero.recZeroCoe with
  | zero => simp [zero_pow hn.ne'] at hw1
  | coe t =>
    have h1 : u=t^n := by exact_mod_cast hw1
    have h2 : v=t^m := by exact_mod_cast hw2
    exact ⟨t,t.isUnit,by rw [h1]; simp,by rw [h2]; simp⟩

/-- For every modulus dividing the isolated powered summand, the two
coprime-exponent coordinates must be powers of one common unit. -/
theorem difference_modulus_common_root {a b c x y z M : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hcop : y.Coprime z)
    (hM : M∣a^x) (h : a^x+b^y=c^z) :
    ∃ t : ZMod M, IsUnit t ∧ (b : ZMod M)=t^z ∧ (c : ZMod M)=t^y := by
  have hac := coprime_ac_de_ab hx hz h hab
  have hbM : b.Coprime M := (hab.symm.pow_right x).of_dvd_right hM
  have hcM : c.Coprime M := (hac.symm.pow_right x).of_dvd_right hM
  have he : (a : ZMod M)^x+(b : ZMod M)^y=(c : ZMod M)^z := by
    simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod M)) h
  have hzM : (a : ZMod M)^x=0 := by
    rw [←Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hM
  rw [hzM,zero_add] at he
  exact unit_common_root hy hz hcop ((ZMod.isUnit_iff_coprime _ _).mpr hbM)
    ((ZMod.isUnit_iff_coprime _ _).mpr hcM) he

/-- In particular the precision ℓ^(x·vℓ(a)) is forced, without truncation. -/
theorem difference_prime_power_common_root {a b c x y z l k : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hcop : y.Coprime z)
    (hl : l^k∣a) (h : a^x+b^y=c^z) :
    ∃ t : ZMod (l^(k*x)), IsUnit t ∧ (b : ZMod (l^(k*x)))=t^z ∧
      (c : ZMod (l^(k*x)))=t^y := by
  have hM : l^(k*x)∣a^x := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hl x
  exact difference_modulus_common_root hx hy hz hab hcop hM h

#print axioms unit_common_root
#print axioms difference_modulus_common_root
#print axioms difference_prime_power_common_root
end ATK.BealCoprimeExponentModulus
