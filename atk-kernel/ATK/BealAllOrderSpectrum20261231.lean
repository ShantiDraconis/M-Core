import ATK.BealPrimeOrderProductBound20261231
import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.Divisors

namespace ATK.BealFreshPrimeOrderSpectrum
open scoped BigOperators

noncomputable def oddPrimePowerDivisors (g : ℕ) : Finset ℕ := by
  classical
  exact g.divisors.filter (fun m => Odd m ∧ IsPrimePow m)

/-- Every odd prime-power divisor of the entire shared order yields a
prime of the isolated contribution with that exact original ratio order. -/
theorem actual_prime_power_divisor_channel {B C D g m : ℕ}
    (hB : 2≤B) (hBC : B<C) (hD : 0<D) (hcop : D.Coprime B)
    (he : D+B^g=C^g) (hodd : Odd m) (hpow : IsPrimePow m) (hm : m∣g) :
    ∃ r : ℕ, ∃ hr : r.Prime, r∣D ∧ m∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((C:ZMod r)/(B:ZMod r))=m) := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff m).mp hpow
  have hpodd : Odd p := hp.odd_of_ne_two (by
    intro h
    have h2m : 2∣m := by rw [←hpk,h];exact dvd_pow_self 2 hk.ne'
    exact hodd.not_two_dvd_nat h2m)
  let D' := C^(p^k)-B^(p^k)
  have hD' : 0<D' := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hBC (pow_ne_zero k hp.ne_zero))
  have hDsub : C^g-B^g=D := by omega
  have hdiv : D'∣D := by
    have hh := Nat.pow_sub_pow_dvd_pow_sub_pow C B (show p^k∣g by rwa [hpk])
    rwa [hDsub] at hh
  have hE : D'+B^(p^k)=C^(p^k) := by
    dsimp[D']
    have h := Nat.pow_lt_pow_left hBC (pow_ne_zero k hp.ne_zero)
    omega
  obtain ⟨r,hr,hrD,hrcong,hord⟩ := actual_stage_prime_congruence hB hBC hD'
    (hcop.of_dvd_left hdiv) hp hpodd (j:=k-1) (by omega) hE
  have hkk : k-1+1=k := by omega
  rw [hkk,hpk] at hrcong hord
  exact ⟨r,hr,dvd_trans hrD hdiv,hrcong,hord⟩

/-- Distinct order labels, even from different prime-power ladders,
must correspond to distinct prime divisors of the same base. -/
theorem actual_all_odd_prime_power_spectrum {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (he : a^x+B^g=C^g) :
    ∃ r : (↥(oddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣a ∧ i.val∣r i-1 ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((C:ZMod (r i))/(B:ZMod (r i)))=i.val) := by
  classical
  have h : ∀ i : ↥(oddPrimePowerDivisors g), ∃ r : ℕ, ∃ hr : r.Prime,
      r∣a^x ∧ i.val∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((C:ZMod r)/(B:ZMod r))=i.val) := by
    intro i
    obtain ⟨hd,ho,hp⟩ := Finset.mem_filter.mp i.property
    exact actual_prime_power_divisor_channel hB hBC (pow_pos ha _) (hcop.pow_left _) he ho hp (Nat.dvd_of_mem_divisors hd)
  choose r hr hd hc ho using h
  refine ⟨r,?_,fun i => ⟨hr i,(hr i).dvd_of_dvd_pow (hd i),hc i,ho i⟩⟩
  intro i j hij
  have hi' : orderOf ((C:ZMod (r i))*(B:ZMod (r i))⁻¹)=i.val := by
    letI : Fact (r i).Prime := ⟨hr i⟩
    simpa [div_eq_mul_inv] using ho i
  have hj' : orderOf ((C:ZMod (r j))*(B:ZMod (r j))⁻¹)=j.val := by
    letI : Fact (r j).Prime := ⟨hr j⟩
    simpa [div_eq_mul_inv] using ho j
  exact Subtype.ext (hi'.symm.trans ((congrArg (fun n : ℕ => orderOf ((C:ZMod n)*(B:ZMod n)⁻¹)) hij).trans hj'))

/-- Cross-prime bound: retain all odd prime powers of the common order
simultaneously, rather than only their count or only one prime ladder. -/
theorem actual_all_odd_prime_power_product_bound {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (he : a^x+B^g=C^g) :
    (∏ i : ↥(oddPrimePowerDivisors g), (i.val+1))≤a := by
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
  have hprod : (∏ i : ↥(oddPrimePowerDivisors g),(i.val+1)) ≤ ∏ i : ↥(oddPrimePowerDivisors g),r i := by
    apply Finset.prod_le_prod
    intro i _
    obtain ⟨hp',_,hd,_⟩ := hr i
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp'.one_lt) hd
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h (Nat.sub_lt hp'.pos (by decide : 0<1)))
  exact hprod.trans (Nat.le_of_dvd ha hdiv)

theorem actual_gcd_odd_prime_power_product_bound {a b c x y z : ℕ}
    (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    (∏ i : ↥(oddPrimePowerDivisors (Nat.gcd y z)), (i.val+1))≤a := by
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
  exact actual_all_odd_prime_power_product_bound hB hBC ha hx (hab.pow_right _) hEq

#print axioms actual_prime_power_divisor_channel
#print axioms actual_all_odd_prime_power_spectrum
#print axioms actual_all_odd_prime_power_product_bound
#print axioms actual_gcd_odd_prime_power_product_bound
end ATK.BealFreshPrimeOrderSpectrum
