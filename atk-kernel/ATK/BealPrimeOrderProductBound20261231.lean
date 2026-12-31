import ATK.BealFreshPrimeOrderSpectrum20261231

namespace ATK.BealFreshPrimeOrderSpectrum
open scoped BigOperators

/-- The exact order labels distinguish the selected primes, even if the
common order is ramified. Thus all stage channels occur simultaneously. -/
theorem actual_prime_power_order_spectrum {B C a x p k : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hp : p.Prime) (ho : Odd p)
    (he : a^x+B^(p^k)=C^(p^k)) :
    ∃ r : Fin k → ℕ, Function.Injective r ∧
      (∀ i, ∃ hr : (r i).Prime, r i∣a ∧ p^(i.val+1)∣r i-1 ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((C:ZMod (r i))/(B:ZMod (r i)))=p^(i.val+1))) := by
  classical
  have hh : ∀ i : Fin k, ∃ r : ℕ, ∃ hr : r.Prime,
      r∣a^x ∧ p^(i.val+1)∣r-1 ∧
        (letI : Fact r.Prime := ⟨hr⟩;
          orderOf ((C:ZMod r)/(B:ZMod r))=p^(i.val+1)) :=
    fun i => actual_stage_prime_congruence hB hBC (pow_pos ha _) (hcop.pow_left _) hp ho i.isLt he
  choose r hr hdiv hcong hord using hh
  refine ⟨r,?_, fun i => ⟨hr i,(hr i).dvd_of_dvd_pow (hdiv i),hcong i,hord i⟩⟩
  intro i j hij
  have hi := hord i
  have hj := hord j
  -- Both labels describe the same original ratio in the same finite field.
  have hi' : orderOf ((C:ZMod (r i))*(B:ZMod (r i))⁻¹)=p^(i.val+1) := by
    letI : Fact (r i).Prime := ⟨hr i⟩
    simpa [div_eq_mul_inv] using hi
  have hj' : orderOf ((C:ZMod (r j))*(B:ZMod (r j))⁻¹)=p^(j.val+1) := by
    letI : Fact (r j).Prime := ⟨hr j⟩
    simpa [div_eq_mul_inv] using hj
  have heq : p^(i.val+1)=p^(j.val+1) :=
    hi'.symm.trans ((congrArg (fun n : ℕ => orderOf ((C:ZMod n)*(B:ZMod n)⁻¹)) hij).trans hj')
  have hidx := Nat.pow_right_injective hp.two_le heq
  exact Fin.ext (by omega)

/-- Product of all stage lower bounds divides no artificial object:
it is bounded by the original base a via distinct actual prime divisors. -/
theorem actual_prime_power_product_bound {B C a x p k : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hp : p.Prime) (ho : Odd p)
    (he : a^x+B^(p^k)=C^(p^k)) :
    (∏ i : Fin k, (p^(i.val+1)+1))≤a := by
  classical
  obtain ⟨r,hinj,hr⟩ := actual_prime_power_order_spectrum hB hBC ha hx hcop hp ho he
  have hsubset : Finset.univ.image r ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hq,hd,_,_⟩ := hr i
    exact hq.mem_primeFactors hd ha.ne'
  have hdiv : (∏ i : Fin k, r i)∣a := by
    have hh := dvd_trans (Finset.prod_dvd_prod_of_subset (s:=Finset.univ.image r) (t:=a.primeFactors) (f:=id) hsubset)
      (Nat.prod_primeFactors_dvd a)
    rwa [Finset.prod_image (fun i _ j _ h=>hinj h)] at hh
  have hprod : (∏ i : Fin k,(p^(i.val+1)+1)) ≤ ∏ i : Fin k,r i := by
    apply Finset.prod_le_prod
    intro i _
    obtain ⟨hp',_,hd,_⟩ := hr i
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp'.one_lt) hd
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h (Nat.sub_lt hp'.pos (by decide : 0<1)))
  exact hprod.trans (Nat.le_of_dvd ha hdiv)

/-- Native equation powers; the inequality determines a lower bound
for a even when a shares the common order. -/
theorem actual_beal_prime_power_product_bound {a b c x u v p k : ℕ}
    (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hu : 0<u)
    (hab : a.Coprime b) (hp : p.Prime) (ho : Odd p)
    (he : a^x+b^(p^k*u)=c^(p^k*v)) :
    (∏ i : Fin k, (p^(i.val+1)+1))≤a := by
  have hEq : a^x+(b^u)^(p^k)=(c^v)^(p^k) := by
    rw [←pow_mul,←pow_mul,mul_comm u (p^k),mul_comm v (p^k)]
    exact he
  have hB : 2≤b^u := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤u by omega))
  have hBC : b^u<c^v := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h (p^k)
    have hpos : 0<a^x := pow_pos ha _
    omega
  exact actual_prime_power_product_bound hB hBC ha hx (hab.pow_right _) hp ho hEq

#print axioms actual_prime_power_order_spectrum
#print axioms actual_prime_power_product_bound
#print axioms actual_beal_prime_power_product_bound
end ATK.BealFreshPrimeOrderSpectrum
