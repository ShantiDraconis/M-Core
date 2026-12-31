import ATK.BealDifferenceInitialProduct20261231
import Mathlib.Data.Nat.GCD.BigOperators

namespace ATK.BealSignedSumSpectrum
open ATK.BealDifferenceLight
open scoped BigOperators

/-- Preserve the entire gcd of the initial factor with the isolated base,
not only its radical, in either difference orientation. -/
theorem actual_difference_initial_gcd_bound {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C) (he : a^x+B^g=C^g) :
    Nat.gcd a (C-B) *
        (∏ i : ↥(oddPrimePowerDivisors g), (2*i.val+1)) ≤ a := by
  classical
  obtain ⟨r,_,hdiv,hr⟩ := actual_difference_initial_product hB hBC ha hx hcop hcopBC he
  have hpdiv : (∏ i, r i)∣a := dvd_trans (dvd_mul_left _ _) hdiv
  have hcop' : (Nat.gcd a (C-B)).Coprime (∏ i, r i) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    obtain ⟨hp,_,_,ho⟩ := hr i
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hinit := initial_difference_prime_order_one hp hBC hcopBC (dvd_trans hd (Nat.gcd_dvd_right a (C-B)))
    letI : Fact (r i).Prime := ⟨hp⟩
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) (ho.symm.trans hinit)
  have hwhole := hcop'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a (C-B)) hpdiv
  apply le_trans (Nat.mul_le_mul_left _ (show (∏ i : ↥(oddPrimePowerDivisors g), (2*i.val+1)) ≤ ∏ i, r i from ?_)) (Nat.le_of_dvd ha hwhole)
  apply Finset.prod_le_prod
  intro i _
  obtain ⟨_,_,h,_⟩ := hr i
  exact h

/-- Full prime multiplicities in difference orientation, including all
initial factors and all fresh labelled channels. -/
theorem actual_difference_full_valuation_product {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C) (he : a^x+B^g=C^g) :
    ∃ r : (↥(oddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ((∏ q ∈ (C-B).primeFactors, q^a.factorization q) *
         (∏ i, (r i)^a.factorization (r i)))∣a ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣a ∧ 2*i.val+1≤r i ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((C:ZMod (r i))/(B:ZMod (r i)))=i.val) := by
  classical
  obtain ⟨r,hinj,_,hr⟩ := actual_difference_initial_product hB hBC ha hx hcop hcopBC he
  have hsub : C^g-B^g=a^x := by omega
  have hinitial : C-B∣a^x := by rw [←hsub]; exact Nat.sub_dvd_pow_sub_pow C B g
  have hs₀ : (C-B).primeFactors ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact hp.mem_primeFactors (hp.dvd_of_dvd_pow (dvd_trans hd hinitial)) ha.ne'
  have hs₁ : Finset.univ.image r ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp,hd,_,_⟩ := hr i
    exact hp.mem_primeFactors hd ha.ne'
  have hdis : Disjoint (C-B).primeFactors (Finset.univ.image r) := by
    rw [Finset.disjoint_left]
    intro q hq₀ hq₁
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hq₁
    subst q
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq₀
    obtain ⟨_,_,_,ho⟩ := hr i
    have h := initial_difference_prime_order_one hp hBC hcopBC hd
    letI : Fact (r i).Prime := ⟨hp⟩
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) (ho.symm.trans h)
  have hsubset : (C-B).primeFactors ∪ Finset.univ.image r ⊆ a.primeFactors :=
    Finset.union_subset hs₀ hs₁
  have hdiv := Finset.prod_dvd_prod_of_subset
    (s:=(C-B).primeFactors ∪ Finset.univ.image r) (t:=a.primeFactors)
    (f:=fun q=>q^a.factorization q) hsubset
  rw [←Nat.prod_primeFactors_pow_factorization ha.ne',Finset.prod_union hdis,
     Finset.prod_image (fun i _ j _ h=>hinj h)] at hdiv
  exact ⟨r,hinj,hdiv,hr⟩

#print axioms actual_difference_initial_gcd_bound
#print axioms actual_difference_full_valuation_product
end ATK.BealSignedSumSpectrum
