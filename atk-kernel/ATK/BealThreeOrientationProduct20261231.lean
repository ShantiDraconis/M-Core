import ATK.BealAllOrderSpectrum20261231
import ATK.BealSignedGcdProduct20261231
namespace ATK.BealSignedSumSpectrum
open ATK.BealFreshPrimeOrderSpectrum
open scoped BigOperators
theorem actual_all_odd_prime_power_double_product_bound {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (he : a^x+B^g=C^g) :
    (∏ i : ↥(oddPrimePowerDivisors g), (2*i.val+1))≤a := by
  classical
  obtain ⟨r,hinj,hr⟩ := actual_all_odd_prime_power_spectrum hB hBC ha hx hcop he
  have hsubset : Finset.univ.image r ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hq,hd,_,_⟩ := hr i
    exact hq.mem_primeFactors hd ha.ne'
  have hdiv : (∏ i : ↥(oddPrimePowerDivisors g), r i)∣a := by
    have hh := dvd_trans (Finset.prod_dvd_prod_of_subset (s:=Finset.univ.image r) (t:=a.primeFactors) (f:=id) hsubset)
      (Nat.prod_primeFactors_dvd a)
    rwa [Finset.prod_image (fun i _ j _ h=>hinj h)] at hh
  have hprod : (∏ i : ↥(oddPrimePowerDivisors g),(2*i.val+1)) ≤ ∏ i : ↥(oddPrimePowerDivisors g),r i := by
    apply Finset.prod_le_prod
    intro i _
    obtain ⟨hp',_,hd,_⟩ := hr i
    obtain ⟨_,ho,hpow⟩ := Finset.mem_filter.mp i.property
    exact odd_order_prime_lower hpow.one_lt ho hp' hd
  exact hprod.trans (Nat.le_of_dvd ha hdiv)

theorem actual_gcd_odd_prime_power_double_product_bound {a b c x y z : ℕ}
    (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    (∏ i : ↥(oddPrimePowerDivisors (Nat.gcd y z)), (2*i.val+1))≤a := by
  let g := Nat.gcd y z
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left y z
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right y z
  have hu0 : 0<u := by
    by_contra! h
    have hh : u=0 := by omega
    rw [hh,mul_zero] at hu
    omega
  have hEq : a^x+(b^u)^g=(c^v)^g := by
    rw [←pow_mul,←pow_mul,mul_comm u g,mul_comm v g,←hu,←hv]
    exact he
  have hB : 2≤b^u := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤u by omega))
  have hBC : b^u<c^v := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h g
    have hpos : 0<a^x := pow_pos ha _
    omega
  exact actual_all_odd_prime_power_double_product_bound hB hBC ha hx (hab.pow_right _) hEq

/-- Cross-period product for actual independent shared orders, with
both difference orientations and the signed additive initial factor.
Each factor carries its own original base and no parameter is fixed
from a conjecture. -/
theorem actual_three_orientation_gcd_product
    {a b c x y z g : ℕ} (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hg : Odd g) (hgx : g∣x) (hgy : g∣y)
    (he : a^x+b^y=c^z) :
    ((∏ i : ↥(oddPrimePowerDivisors (Nat.gcd y z)), (2*i.val+1)) *
      (∏ i : ↥(oddPrimePowerDivisors (Nat.gcd x z)), (2*i.val+1))) *
      (Nat.gcd c (a^(x/g)+b^(y/g)) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))) ≤ a*b*c := by
  have hf := actual_gcd_odd_prime_power_double_product_bound (show 0<a by omega) hb hx hy hab he
  have hs := actual_gcd_odd_prime_power_double_product_bound (show 0<b by omega) ha hy hx hab.symm (show b^y+a^x=c^z by rw [add_comm]; exact he)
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

#print axioms actual_all_odd_prime_power_double_product_bound
#print axioms actual_gcd_odd_prime_power_double_product_bound
#print axioms actual_three_orientation_gcd_product
end ATK.BealSignedSumSpectrum
