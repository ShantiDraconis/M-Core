import ATK.BealSignedValuationProduct20261231
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators

/-- Difference orientation at arbitrary shared order. The local valuation
is exact for every odd initial prime, not only for prime exponents. -/
theorem actual_odd_difference_initial_valuation {A B C x g p : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hg : 0<g)
    (hBC : B<C) (hcop : B.Coprime C) (he : A^x+B^g=C^g)
    (hpd : p∣C-B) :
    x*padicValNat p A = padicValNat p (C-B)+padicValNat p g := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpC : ¬p∣C := by
    intro hC
    have hh : C=B+(C-B) := by omega
    have hpB : p∣B := by
      have h := Nat.dvd_sub hC hpd
      rw [hh] at h
      simpa using h
    have h := Nat.dvd_gcd hpB hC
    rw [hcop.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have h := padicValNat.pow_sub_pow hpo hBC hpd hpC hg.ne'
  have hs : C^g-B^g=A^x := by omega
  rw [hs,padicValNat.pow] at h
  exact h

/-- The signed additive and both difference channels carry the exact
local valuation identities in one actual equation, with the three shared
pairwise orders independent, so no equal exponent condition is imposed. -/
theorem actual_three_orientation_initial_valuation
    {a b c x y z g h k p q r : ℕ} (hg : Odd g) (hh : 0<h) (hk : 0<k)
    (hgx : g∣x) (hgy : g∣y) (hhy : h∣y) (hhz : h∣z) (hkx : k∣x) (hkz : k∣z)
    (hp : p.Prime) (hpo : Odd p) (hq : q.Prime) (hqo : Odd q)
    (hr : r.Prime) (hro : Odd r)
    (hc : 0<c) (ha : 0<a) (hb : 0<b)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a^x+b^y=c^z)
    (hpd : p∣a^(x/g)+b^(y/g))
    (hqd : q∣c^(z/h)-b^(y/h))
    (hrd : r∣c^(z/k)-a^(x/k)) :
    (z*padicValNat p c = padicValNat p (a^(x/g)+b^(y/g))+padicValNat p g) ∧
    (x*padicValNat q a = padicValNat q (c^(z/h)-b^(y/h))+padicValNat q h) ∧
    (y*padicValNat r b = padicValNat r (c^(z/k)-a^(x/k))+padicValNat r k) := by
  have hS : (a^(x/g))^g+(b^(y/g))^g=c^z := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hgx,Nat.div_mul_cancel hgy]
    exact he
  have hD₁ : a^x+(b^(y/h))^h=(c^(z/h))^h := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hhy,Nat.div_mul_cancel hhz]
    exact he
  have hD₂ : b^y+(a^(x/k))^k=(c^(z/k))^k := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hkx,Nat.div_mul_cancel hkz,add_comm]
    exact he
  have hB : b^(y/h)<c^(z/h) := by
    by_contra! hf
    have hle := Nat.pow_le_pow_left hf h
    have hpos := pow_pos ha x
    omega
  have hA : a^(x/k)<c^(z/k) := by
    by_contra! hf
    have hle := Nat.pow_le_pow_left hf k
    have hpos := pow_pos hb y
    omega
  exact ⟨actual_odd_initial_valuation hp hpo hg hc ((hab.pow_left _).pow_right _) hS hpd,
    actual_odd_difference_initial_valuation hq hqo hh hB ((hbc.pow_left _).pow_right _) hD₁ hqd,
    actual_odd_difference_initial_valuation hr hro hk hA ((hac.pow_left _).pow_right _) hD₂ hrd⟩

#print axioms actual_odd_difference_initial_valuation
#print axioms actual_three_orientation_initial_valuation
end ATK.BealSignedSumSpectrum
