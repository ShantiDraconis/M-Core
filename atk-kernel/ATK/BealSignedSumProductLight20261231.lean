import ATK.BealSignedSumSpectrumLight20261231
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators
noncomputable def signedOddPrimePowerDivisors (g : ℕ) : Finset ℕ := by
  classical
  exact g.divisors.filter (fun m => Odd m ∧ IsPrimePow m)
theorem actual_all_signed_spectrum {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    ∃ r : (↥(signedOddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣c ∧ i.val∣r i-1 ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((A:ZMod (r i))/(-(B:ZMod (r i))))=i.val) := by
  classical
  have h : ∀ i : ↥(signedOddPrimePowerDivisors g), ∃ r : ℕ, ∃ hr : r.Prime,
      r∣c^z ∧ i.val∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((A:ZMod r)/(-(B:ZMod r)))=i.val) := by
    intro i
    obtain ⟨hd,ho,hp⟩ := Finset.mem_filter.mp i.property
    rw [←he]
    exact actual_signed_prime_power_channel hA hB hcop hg (Nat.dvd_of_mem_divisors hd) ho hp
  choose r hr hd hcong ho using h
  refine ⟨r,?_,fun i => ⟨hr i,(hr i).dvd_of_dvd_pow (hd i),hcong i,ho i⟩⟩
  intro i j hij
  have hi' : orderOf ((A:ZMod (r i))*(-(B:ZMod (r i)))⁻¹)=i.val := by
    letI : Fact (r i).Prime := ⟨hr i⟩
    simpa [div_eq_mul_inv] using ho i
  have hj' : orderOf ((A:ZMod (r j))*(-(B:ZMod (r j)))⁻¹)=j.val := by
    letI : Fact (r j).Prime := ⟨hr j⟩
    simpa [div_eq_mul_inv] using ho j
  exact Subtype.ext (hi'.symm.trans ((congrArg (fun n : ℕ => orderOf ((A:ZMod n)*(-(B:ZMod n))⁻¹)) hij).trans hj'))

/-- Cross-prime bound: retain all odd prime powers of the common order
simultaneously, rather than only their count or only one prime ladder. -/
theorem actual_all_signed_product_bound {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    (∏ i : ↥(signedOddPrimePowerDivisors g), (i.val+1))≤c := by
  classical
  obtain ⟨r,hinj,hr⟩ := actual_all_signed_spectrum hA hB hc hz hg hcop he
  have hsubset : Finset.univ.image r ⊆ c.primeFactors := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hq,hd,_,_⟩ := hr i
    exact hq.mem_primeFactors hd hc.ne'
  have hdiv : (∏ i : ↥(signedOddPrimePowerDivisors g), r i)∣c := by
    have hh := dvd_trans (Finset.prod_dvd_prod_of_subset (s:=Finset.univ.image r) (t:=c.primeFactors) (f:=id) hsubset)
      (Nat.prod_primeFactors_dvd c)
    rwa [Finset.prod_image (fun i _ j _ h=>hinj h)] at hh
  have hprod : (∏ i : ↥(signedOddPrimePowerDivisors g),(i.val+1)) ≤ ∏ i : ↥(signedOddPrimePowerDivisors g),r i := by
    apply Finset.prod_le_prod
    intro i _
    obtain ⟨hp',_,hd,_⟩ := hr i
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp'.one_lt) hd
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h (Nat.sub_lt hp'.pos (by decide : 0<1)))
  exact hprod.trans (Nat.le_of_dvd hc hdiv)

/-- A channel labelled by a nontrivial odd order necessarily has modulus
at least twice that order plus one, retaining parity and the order. -/
theorem odd_order_prime_lower {m r : ℕ} (hm : 1<m) (ho : Odd m)
    (hr : r.Prime) (hd : m∣r-1) : 2*m+1≤r := by
  have hrne : r≠2 := by
    intro h
    subst r
    have hd' : m∣1 := by simpa using hd
    exact (by omega : ¬m≤1) (Nat.le_of_dvd (by decide) hd')
  obtain ⟨k,hk⟩ := hr.odd_of_ne_two hrne
  have h2 : 2∣r-1 := ⟨k,by omega⟩
  have hdiv := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hd
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hdiv
  omega

theorem actual_all_signed_double_product_bound {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))≤c := by
  classical
  obtain ⟨r,hinj,hr⟩ := actual_all_signed_spectrum hA hB hc hz hg hcop he
  have hsubset : Finset.univ.image r ⊆ c.primeFactors := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hq,hd,_,_⟩ := hr i
    exact hq.mem_primeFactors hd hc.ne'
  have hdiv : (∏ i : ↥(signedOddPrimePowerDivisors g), r i)∣c := by
    have hh := dvd_trans (Finset.prod_dvd_prod_of_subset (s:=Finset.univ.image r) (t:=c.primeFactors) (f:=id) hsubset)
      (Nat.prod_primeFactors_dvd c)
    rwa [Finset.prod_image (fun i _ j _ h=>hinj h)] at hh
  have hprod : (∏ i : ↥(signedOddPrimePowerDivisors g),(2*i.val+1)) ≤ ∏ i : ↥(signedOddPrimePowerDivisors g),r i := by
    apply Finset.prod_le_prod
    intro i _
    obtain ⟨hp',_,hd,_⟩ := hr i
    obtain ⟨_,ho,hpow⟩ := Finset.mem_filter.mp i.property
    obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff i.val).mp hpow
    have hlt : (1 : ℕ) < (i : ℕ) := by
      rw [←hpk]
      exact one_lt_pow₀ hp.one_lt hk.ne'
    exact odd_order_prime_lower hlt ho hp' hd
  exact hprod.trans (Nat.le_of_dvd hc hdiv)

#print axioms actual_all_signed_spectrum
#print axioms actual_all_signed_product_bound
#print axioms odd_order_prime_lower
#print axioms actual_all_signed_double_product_bound
end ATK.BealSignedSumSpectrum
