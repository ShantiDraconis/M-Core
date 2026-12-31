import ATK.BealSignedSumProductLight20261231
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators

/-- The initial factor has order one, so none of its primes can coincide
with a later signed prime-power channel. -/
theorem initial_sum_prime_order_one {A B r : ℕ}
    (hr : r.Prime) (hab : A.Coprime B) (hd : r∣A+B) :
    letI : Fact r.Prime := ⟨hr⟩
    orderOf ((A:ZMod r)/(-(B:ZMod r)))=1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have hB : (B:ZMod r)≠0 := by
    intro hh
    have hBd := (ZMod.natCast_eq_zero_iff B r).mp hh
    have hAd : r∣A := by simpa using Nat.dvd_sub hd hBd
    have h := Nat.dvd_gcd hAd hBd
    rw [hab.gcd_eq_one] at h
    exact hr.not_dvd_one h
  have hsum := (ZMod.natCast_eq_zero_iff (A+B) r).mpr hd
  push_cast at hsum
  have hratio : (A:ZMod r)/(-(B:ZMod r))=1 := by
    apply (div_eq_iff (neg_ne_zero.mpr hB)).mpr
    rw [one_mul]
    linear_combination hsum
  rw [hratio,orderOf_one]

/-- Retain every prime of the initial factor as well as every labelled
fresh prime from all odd prime-power divisors. The entire product of
actual distinct primes divides the original output base. -/
theorem actual_all_signed_initial_product {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    ∃ r : (↥(signedOddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ((∏ q ∈ (A+B).primeFactors, q) * (∏ i, r i)) ∣ c ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣c ∧ 2*i.val+1≤r i ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((A:ZMod (r i))/(-(B:ZMod (r i))))=i.val) := by
  classical
  obtain ⟨r,hinj,hr⟩ := actual_all_signed_spectrum hA hB hc hz hg hcop he
  have hinitial : A+B ∣ c^z := by rw [←he]; exact hg.nat_add_dvd_pow_add_pow A B
  have hs₀ : (A+B).primeFactors ⊆ c.primeFactors := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact hp.mem_primeFactors (hp.dvd_of_dvd_pow (dvd_trans hd hinitial)) hc.ne'
  have hs₁ : Finset.univ.image r ⊆ c.primeFactors := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp,hd,_,_⟩ := hr i
    exact hp.mem_primeFactors hd hc.ne'
  have hdis : Disjoint (A+B).primeFactors (Finset.univ.image r) := by
    rw [Finset.disjoint_left]
    intro q hq₀ hq₁
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hq₁
    subst q
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq₀
    obtain ⟨hp',_,_,ho⟩ := hr i
    have h := initial_sum_prime_order_one hp hcop hd
    letI : Fact (r i).Prime := ⟨hp⟩
    have hEq : i.val=1 := ho.symm.trans h
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) hEq
  have hsubset : (A+B).primeFactors ∪ Finset.univ.image r ⊆ c.primeFactors :=
    Finset.union_subset hs₀ hs₁
  have hdiv := dvd_trans (Finset.prod_dvd_prod_of_subset (s:=(A+B).primeFactors ∪ Finset.univ.image r) (t:=c.primeFactors) (f:=id) hsubset) (Nat.prod_primeFactors_dvd c)
  rw [Finset.prod_union hdis,Finset.prod_image (fun i _ j _ h=>hinj h)] at hdiv
  refine ⟨r,hinj,hdiv,?_⟩
  intro i
  obtain ⟨hp,hd,hmod,ho⟩ := hr i
  obtain ⟨_,hod,hm⟩ := Finset.mem_filter.mp i.property
  exact ⟨hp,hd,odd_order_prime_lower hm.one_lt hod hp hmod,ho⟩

theorem actual_all_signed_initial_bound {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    (∏ q ∈ (A+B).primeFactors, q) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)) ≤ c := by
  classical
  obtain ⟨r,_,hdiv,hr⟩ := actual_all_signed_initial_product hA hB hc hz hg hcop he
  apply le_trans (Nat.mul_le_mul_left _ (show (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))≤ ∏ i, r i from ?_)) (Nat.le_of_dvd hc hdiv)
  apply Finset.prod_le_prod
  intro i _
  obtain ⟨_,_,h,_⟩ := hr i
  exact h

#print axioms initial_sum_prime_order_one
#print axioms actual_all_signed_initial_product
#print axioms actual_all_signed_initial_bound
end ATK.BealSignedSumSpectrum

namespace ATK.BealSignedSumSpectrum
open scoped BigOperators

/-- Exact original equation, preserving the order-one factor as a
parameter determined by the actual bases (not a synthetic bound). -/
theorem actual_signed_initial_exclusion {a b c x y z g : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c) (hz : 0<z)
    (hcop : a.Coprime b) (hg : Odd g) (hx : 0<x) (hy : 0<y)
    (hsmall : c < (∏ q ∈ (a^x+b^y).primeFactors, q) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))) :
    a^(g*x)+b^(g*y)≠c^z := by
  intro he
  have ha' : 2≤a^x := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤x by omega))
  have hb' : 2≤b^y := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y by omega))
  have hEq : (a^x)^g+(b^y)^g=c^z := by
    rw [←pow_mul,←pow_mul,mul_comm x g,mul_comm y g]
    exact he
  exact not_lt_of_ge (actual_all_signed_initial_bound ha' hb' hc hz hg ((hcop.pow_left _).pow_right _) hEq) hsmall

#print axioms actual_signed_initial_exclusion
end ATK.BealSignedSumSpectrum
