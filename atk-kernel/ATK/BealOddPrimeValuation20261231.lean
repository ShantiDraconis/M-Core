import ATK.BealFermatDescent
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

namespace ATK.BealOddPrimeValuation
open ATK.BealReduction ATK.BealFermatDescent

/-- Exact ramified-prime restriction for every odd repeated prime exponent,
in the difference orientation. It also applies to an arbitrary positive
exponent q (not just prime q). -/
theorem difference_ramified_valuation {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : q ≠ 0)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (h : a^q+b^p=c^p) :
    (p∣a ↔ p∣(c-b)) ∧
    (p∣a → q * padicValNat p a = padicValNat p (c-b) + 1 ∧ p^(q-1) ∣ c-b) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hbc : b<c := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn p
    have hpos := pow_pos ha q
    omega
  have hsub : c^p-b^p=a^q := by omega
  have hcast : (a : ZMod p)^q+(b : ZMod p)=(c : ZMod p) := by
    have he := congrArg (fun z : ℕ => (z : ZMod p)) h
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.pow_card] using he
  have hdcast : ((c-b : ℕ) : ZMod p) = (a : ZMod p)^q := by
    rw [Nat.cast_sub hbc.le]
    linear_combination -hcast
  have equiv : p∣a ↔ p∣c-b := by
    rw [← ZMod.natCast_eq_zero_iff a p, ← ZMod.natCast_eq_zero_iff (c-b) p, hdcast]
    exact ⟨fun hz => by rw [hz,zero_pow hq], fun hz => eq_zero_of_pow_eq_zero hz⟩
  refine ⟨equiv,?_⟩
  intro hpa
  have hpd := equiv.mp hpa
  have hpb : ¬p∣b := by
    intro hpb
    have hv := Nat.dvd_gcd hpa hpb
    rw [hab.gcd_eq_one] at hv
    exact hp.not_dvd_one hv
  have hpc : ¬p∣c := by
    intro hpc
    have hh := Nat.dvd_sub hpc hpd
    rw [Nat.sub_sub_self hbc.le] at hh
    exact hpb hh
  have hLTE := padicValNat.pow_sub_pow hodd hbc hpd hpc hp.ne_zero
  rw [hsub, padicValNat.pow, padicValNat_self] at hLTE
  refine ⟨hLTE,?_⟩
  have hval : 1 ≤ padicValNat p a := (padicValNat_dvd_iff_le ha.ne').mp (by simpa using hpa)
  have hmul : q ≤ q * padicValNat p a := by simpa using Nat.mul_le_mul_left q hval
  apply (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hbc)).mpr
  omega

/-- Exact ramified-prime restriction for every odd repeated prime exponent,
in the sum orientation. -/
theorem sum_ramified_valuation {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : q ≠ 0)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (h : a^p+b^p=c^q) :
    (p∣c ↔ p∣a+b) ∧
    (p∣c → q * padicValNat p c = padicValNat p (a+b) + 1 ∧ p^(q-1) ∣ a+b) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hcast : (a : ZMod p)+(b : ZMod p)=(c : ZMod p)^q := by
    have he := congrArg (fun z : ℕ => (z : ZMod p)) h
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.pow_card] using he
  have equiv : p∣c ↔ p∣a+b := by
    rw [← ZMod.natCast_eq_zero_iff c p, ← ZMod.natCast_eq_zero_iff (a+b) p, Nat.cast_add, hcast]
    exact ⟨fun hz => by rw [hz,zero_pow hq], fun hz => eq_zero_of_pow_eq_zero hz⟩
  refine ⟨equiv,?_⟩
  intro hpc
  have hpd := equiv.mp hpc
  have hpa : ¬p∣a := by
    intro hpa
    have hpb : p∣b := by simpa using Nat.dvd_sub hpd hpa
    have hv := Nat.dvd_gcd hpa hpb
    rw [hab.gcd_eq_one] at hv
    exact hp.not_dvd_one hv
  have hLTE := padicValNat.pow_add_pow hodd hpd hpa hodd
  rw [h, padicValNat.pow, padicValNat_self] at hLTE
  refine ⟨hLTE,?_⟩
  have hval : 1 ≤ padicValNat p c := (padicValNat_dvd_iff_le hc.ne').mp (by simpa using hpc)
  have hmul : q ≤ q * padicValNat p c := by simpa using Nat.mul_le_mul_left q hval
  apply (padicValNat_dvd_iff_le (show a+b ≠ 0 by omega)).mpr
  omega

#print axioms difference_ramified_valuation
#print axioms sum_ramified_valuation
end ATK.BealOddPrimeValuation
