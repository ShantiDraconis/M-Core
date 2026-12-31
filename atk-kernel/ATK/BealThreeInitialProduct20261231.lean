import ATK.BealDifferenceValuationProduct20261231
import ATK.BealSignedGcdProduct20261231
namespace ATK.BealSignedSumSpectrum
open ATK.BealDifferenceLight
open scoped BigOperators

/-- Actual isolated base a: any common order of y and z. The initial
difference is computed from the original exponents. -/
theorem actual_difference_gcd_divisor_bound {a b c x y z h : ℕ}
    (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hhy : h∣y) (hhz : h∣z)
    (hab : a.Coprime b) (hbc : b.Coprime c) (he : a^x+b^y=c^z) :
    Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), (2*i.val+1)) ≤ a := by
  have hu : 0 < y/h := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hhy
    rw [hh,zero_mul] at he
    omega
  have hEq : a^x+(b^(y/h))^h=(c^(z/h))^h := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hhy,Nat.div_mul_cancel hhz]
    exact he
  have hB : 2≤b^(y/h) := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y/h by omega))
  have hBC : b^(y/h)<c^(z/h) := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh h
    have hpos := pow_pos ha x
    omega
  exact actual_difference_initial_gcd_bound hB hBC ha hx (hab.pow_right _) ((hbc.pow_left _).pow_right _) hEq

/-- All three original bases are retained, their three common orders are
independent, and none of the initial factor gcds is discarded. -/
theorem actual_three_initial_gcd_product
    {a b c x y z g h k : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hg : Odd g) (hgx : g∣x) (hgy : g∣y)
    (hhy : h∣y) (hhz : h∣z) (hkx : k∣x) (hkz : k∣z)
    (he : a^x+b^y=c^z) :
    (Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), (2*i.val+1))) *
    (Nat.gcd b (c^(z/k)-a^(x/k)) *
        (∏ i : ↥(oddPrimePowerDivisors k), (2*i.val+1))) *
    (Nat.gcd c (a^(x/g)+b^(y/g)) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))) ≤ a*b*c := by
  have hf := actual_difference_gcd_divisor_bound (show 0<a by omega) hb hx hy hhy hhz hab hbc he
  have hs := actual_difference_gcd_divisor_bound (show 0<b by omega) ha hy hx hkx hkz hab.symm hac
    (show b^y+a^x=c^z by rw [add_comm]; exact he)
  have hu : 0 < x/g := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hgx
    rw [hh,zero_mul] at he
    omega
  have hv : 0 < y/g := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hgy
    rw [hh,zero_mul] at he
    omega
  have hEq : (a^(x/g))^g+(b^(y/g))^g=c^z := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hgx,Nat.div_mul_cancel hgy]
    exact he
  have hA : 2≤a^(x/g) := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤x/g by omega))
  have hB : 2≤b^(y/g) := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y/g by omega))
  have ht := actual_signed_initial_gcd_bound hA hB hc hz hg ((hab.pow_left _).pow_right _) hEq
  exact Nat.mul_le_mul (Nat.mul_le_mul hf hs) ht

theorem actual_three_initial_product_exclusion
    {a b c x y z g h k : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hg : Odd g) (hgx : g∣x) (hgy : g∣y)
    (hhy : h∣y) (hhz : h∣z) (hkx : k∣x) (hkz : k∣z)
    (hsmall : a*b*c <
      (Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), (2*i.val+1))) *
      (Nat.gcd b (c^(z/k)-a^(x/k)) *
        (∏ i : ↥(oddPrimePowerDivisors k), (2*i.val+1))) *
      (Nat.gcd c (a^(x/g)+b^(y/g)) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)))) :
    a^x+b^y≠c^z := by
  intro he
  exact not_lt_of_ge (actual_three_initial_gcd_product ha hb hc hx hy hz hab hac hbc
    hg hgx hgy hhy hhz hkx hkz he) hsmall

#print axioms actual_difference_gcd_divisor_bound
#print axioms actual_three_initial_gcd_product
#print axioms actual_three_initial_product_exclusion
end ATK.BealSignedSumSpectrum
