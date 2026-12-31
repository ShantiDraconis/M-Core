import ATK.BealSignedSumProductLight20261231
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators

/-- The full signed order spectrum of the original primitive additive
equation works for every odd divisor g of the shared order, not just
when the shared order itself is odd. -/
theorem actual_gcd_signed_double_product_bound
    {a b c x y z g : ℕ} (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hg : Odd g) (hgx : g∣x) (hgy : g∣y) (he : a^x+b^y=c^z) :
    (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)) ≤ c := by
  obtain ⟨u,hu⟩ := hgx
  obtain ⟨v,hv⟩ := hgy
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
  have hEq : (a^u)^g+(b^v)^g=c^z := by
    rw [←pow_mul,←pow_mul,mul_comm u g,mul_comm v g,←hu,←hv]
    exact he
  have hA : 2≤a^u := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤u by omega))
  have hB : 2≤b^v := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤v by omega))
  exact actual_all_signed_double_product_bound hA hB hc hz hg ((hab.pow_left _).pow_right _) hEq

/-- Entire arbitrary-exponent sector excluded by an explicit integral
product lower bound on the original output base. -/
theorem actual_signed_product_exclusion
    {a b c x y z g : ℕ} (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hg : Odd g) (hgx : g∣x) (hgy : g∣y)
    (hsmall : c < ∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)) :
    a^x+b^y≠c^z := by
  intro he
  exact (not_lt_of_ge (actual_gcd_signed_double_product_bound ha hb hc hx hy hz hab hg hgx hgy he)) hsmall

#print axioms actual_gcd_signed_double_product_bound
#print axioms actual_signed_product_exclusion
end ATK.BealSignedSumSpectrum
