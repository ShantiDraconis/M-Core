import ATK.BealSignedInitialProduct20261231
import Mathlib.NumberTheory.Multiplicity
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators

/-- Full initial p-primary exponent: arbitrary odd shared order g, including
every ramified prime-power factor of g. -/
theorem actual_odd_initial_valuation {A B c z g p : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hg : Odd g)
    (hc : 0<c) (hcop : A.Coprime B) (he : A^g+B^g=c^z)
    (hpd : p∣A+B) :
    z*padicValNat p c = padicValNat p (A+B)+padicValNat p g := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpa : ¬p∣A := by
    intro ha
    have hb : p∣B := by simpa using Nat.dvd_sub hpd ha
    have h := Nat.dvd_gcd ha hb
    rw [hcop.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have h := padicValNat.pow_add_pow hpo hpd hpa hg
  rw [he,padicValNat.pow] at h
  exact h

theorem actual_odd_initial_exponent_bound {A B c z g p : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hg : Odd g)
    (hc : 0<c) (hz : 0<z) (hcop : A.Coprime B) (he : A^g+B^g=c^z)
    (hpd : p∣A+B) (hpos : 0<A+B) :
    p^(z-padicValNat p g)∣A+B := by
  letI : Fact p.Prime := ⟨hp⟩
  have hinit : A+B∣c^z := by rw [←he]; exact hg.nat_add_dvd_pow_add_pow A B
  have hpc := hp.dvd_of_dvd_pow (dvd_trans hpd hinit)
  have hv := actual_odd_initial_valuation hp hpo hg hc hcop he hpd
  have hval : 1≤padicValNat p c := (padicValNat_dvd_iff_le hc.ne').mp (by simpa using hpc)
  have hmul : z≤z*padicValNat p c := by simpa using Nat.mul_le_mul_left z hval
  exact (padicValNat_dvd_iff_le hpos.ne').mpr (by omega)

/-- Exact multiplicities of all initial primes and all fresh channel
primes coexist without double counting in the original c. -/
theorem actual_signed_full_valuation_product {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    ∃ r : (↥(signedOddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ((∏ q ∈ (A+B).primeFactors, q^c.factorization q) *
         (∏ i, (r i)^c.factorization (r i)))∣c ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣c ∧ 2*i.val+1≤r i ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((A:ZMod (r i))/(-(B:ZMod (r i))))=i.val) := by
  classical
  obtain ⟨r,hinj,_,hr⟩ := actual_all_signed_initial_product hA hB hc hz hg hcop he
  have hinitial : A+B∣c^z := by rw [←he]; exact hg.nat_add_dvd_pow_add_pow A B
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
    obtain ⟨_,_,_,ho⟩ := hr i
    have h := initial_sum_prime_order_one hp hcop hd
    letI : Fact (r i).Prime := ⟨hp⟩
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) (ho.symm.trans h)
  have hsubset : (A+B).primeFactors ∪ Finset.univ.image r ⊆ c.primeFactors :=
    Finset.union_subset hs₀ hs₁
  have hdiv := Finset.prod_dvd_prod_of_subset
    (s:=(A+B).primeFactors ∪ Finset.univ.image r) (t:=c.primeFactors)
    (f:=fun q=>q^c.factorization q) hsubset
  rw [←Nat.prod_primeFactors_pow_factorization hc.ne',Finset.prod_union hdis,
     Finset.prod_image (fun i _ j _ h=>hinj h)] at hdiv
  exact ⟨r,hinj,hdiv,hr⟩

#print axioms actual_odd_initial_valuation
#print axioms actual_odd_initial_exponent_bound
#print axioms actual_signed_full_valuation_product
end ATK.BealSignedSumSpectrum
