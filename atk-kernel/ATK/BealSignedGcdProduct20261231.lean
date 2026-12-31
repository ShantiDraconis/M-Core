import ATK.BealSignedInitialProduct20261231
import Mathlib.Data.Nat.GCD.BigOperators
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators

/-- Keep the full common divisor with the initial factor, including
prime multiplicities. It is disjoint from every later order channel. -/
theorem actual_signed_initial_gcd_bound {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    Nat.gcd c (A+B) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)) ≤ c := by
  classical
  obtain ⟨r,_,hdiv,hr⟩ := actual_all_signed_initial_product hA hB hc hz hg hcop he
  have hpdiv : (∏ i, r i)∣c := dvd_trans (dvd_mul_left _ _) hdiv
  have hcop' : (Nat.gcd c (A+B)).Coprime (∏ i, r i) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    obtain ⟨hp,_,_,ho⟩ := hr i
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hinit := initial_sum_prime_order_one hp hcop (dvd_trans hd (Nat.gcd_dvd_right c (A+B)))
    letI : Fact (r i).Prime := ⟨hp⟩
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) (ho.symm.trans hinit)
  have hwhole := hcop'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left c (A+B)) hpdiv
  apply le_trans (Nat.mul_le_mul_left _ (show (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)) ≤ ∏ i, r i from ?_)) (Nat.le_of_dvd hc hwhole)
  apply Finset.prod_le_prod
  intro i _
  obtain ⟨_,_,h,_⟩ := hr i
  exact h

theorem actual_signed_gcd_exclusion {a b c x y z g : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c) (hz : 0<z)
    (hcop : a.Coprime b) (hg : Odd g) (hx : 0<x) (hy : 0<y)
    (hsmall : c < Nat.gcd c (a^x+b^y) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))) :
    a^(g*x)+b^(g*y)≠c^z := by
  intro he
  have ha' : 2≤a^x := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤x by omega))
  have hb' : 2≤b^y := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y by omega))
  have hEq : (a^x)^g+(b^y)^g=c^z := by
    rw [←pow_mul,←pow_mul,mul_comm x g,mul_comm y g]
    exact he
  exact not_lt_of_ge (actual_signed_initial_gcd_bound ha' hb' hc hz hg ((hcop.pow_left _).pow_right _) hEq) hsmall

#print axioms actual_signed_initial_gcd_bound
#print axioms actual_signed_gcd_exclusion
end ATK.BealSignedSumSpectrum
