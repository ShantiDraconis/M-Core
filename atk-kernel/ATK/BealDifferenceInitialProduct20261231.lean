import ATK.BealDifferenceSpectrumLight20261231
import ATK.BealSignedInitialProduct20261231

namespace ATK.BealSignedSumSpectrum
open ATK.BealDifferenceLight
open scoped BigOperators

/-- Initial primes of the difference orientation carry exact order one.
This proof works even when the entire shared order is even. -/
theorem initial_difference_prime_order_one {B C r : ℕ}
    (hr : r.Prime) (hBC : B<C) (hcop : B.Coprime C)
    (hd : r∣C-B) :
    letI : Fact r.Prime := ⟨hr⟩
    orderOf ((C:ZMod r)/(B:ZMod r))=1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have he : C=B+(C-B) := by omega
  have heZ := congrArg (fun n : ℕ => (n : ZMod r)) he
  push_cast at heZ
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,add_zero] at heZ
  have hB : (B:ZMod r)≠0 := by
    intro hh
    have hBd := (ZMod.natCast_eq_zero_iff B r).mp hh
    have hCd := (ZMod.natCast_eq_zero_iff C r).mp (heZ.trans hh)
    have h := Nat.dvd_gcd hBd hCd
    rw [hcop.gcd_eq_one] at h
    exact hr.not_dvd_one h
  rw [heZ,div_self hB,orderOf_one]

/-- All fresh actual ratio-order primes and all initial divisor primes
are disjoint, and their combined product divides the isolated base. -/
theorem actual_difference_initial_product {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C)
    (he : a^x+B^g=C^g) :
    ∃ r : (↥(oddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ((∏ q ∈ (C-B).primeFactors, q) * (∏ i, r i)) ∣ a ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣a ∧ 2*i.val+1≤r i ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((C:ZMod (r i))/(B:ZMod (r i)))=i.val) := by
  classical
  obtain ⟨r,hinj,hr⟩ := actual_all_odd_prime_power_spectrum hB hBC ha hx hcop he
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
    obtain ⟨hp',_,_,ho⟩ := hr i
    have h := initial_difference_prime_order_one hp hBC hcopBC hd
    letI : Fact (r i).Prime := ⟨hp⟩
    have hEq : i.val=1 := ho.symm.trans h
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) hEq
  have hsubset : (C-B).primeFactors ∪ Finset.univ.image r ⊆ a.primeFactors :=
    Finset.union_subset hs₀ hs₁
  have hdiv := dvd_trans (Finset.prod_dvd_prod_of_subset
    (s:=(C-B).primeFactors ∪ Finset.univ.image r) (t:=a.primeFactors) (f:=id) hsubset)
    (Nat.prod_primeFactors_dvd a)
  rw [Finset.prod_union hdis,Finset.prod_image (fun i _ j _ h=>hinj h)] at hdiv
  refine ⟨r,hinj,hdiv,?_⟩
  intro i
  obtain ⟨hp,hd,hmod,ho⟩ := hr i
  obtain ⟨_,hod,hm⟩ := Finset.mem_filter.mp i.property
  exact ⟨hp,hd,odd_order_prime_lower hm.one_lt hod hp hmod,ho⟩

theorem actual_difference_initial_radical_bound {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C) (he : a^x+B^g=C^g) :
    (∏ q ∈ (C-B).primeFactors, q) *
        (∏ i : ↥(oddPrimePowerDivisors g), (2*i.val+1)) ≤ a := by
  classical
  obtain ⟨r,_,hdiv,hr⟩ := actual_difference_initial_product hB hBC ha hx hcop hcopBC he
  apply le_trans (Nat.mul_le_mul_left _ (show (∏ i : ↥(oddPrimePowerDivisors g), (2*i.val+1))≤ ∏ i, r i from ?_)) (Nat.le_of_dvd ha hdiv)
  apply Finset.prod_le_prod
  intro i _
  obtain ⟨_,_,h,_⟩ := hr i
  exact h

#print axioms initial_difference_prime_order_one
#print axioms actual_difference_initial_product
#print axioms actual_difference_initial_radical_bound
end ATK.BealSignedSumSpectrum
