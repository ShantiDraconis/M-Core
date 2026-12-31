import ATK.BealSignedInitialProduct20261231
namespace ATK.BealSignedSumSpectrum
open scoped BigOperators
/-- A prime dividing a prime-power base equals that base prime. -/
theorem prime_divisor_prime_power_eq {p l s : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hd : p∣l^s) : p=l :=
  ((Nat.dvd_prime hl).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one

/-- Additive counterpart: positive nonunit coprime bases force the
output to have at least two distinct primes whenever any odd prime
divides the common additive order. -/
theorem prime_power_sum_excluded_of_common_odd {A B c z g l s p : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : c=l^s) (hl : l.Prime) (hz : 0<z)
    (hg : Odd g) (hp : p.Prime) (hpo : Odd p) (hpg : p∣g)
    (hcop : A.Coprime B) :
    A^g+B^g≠c^z := by
  intro he
  have hinit : A+B∣c^z := by rw [←he]; exact hg.nat_add_dvd_pow_add_pow A B
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show A+B≠1 by omega)
  have hqc : q∣c := hq.dvd_of_dvd_pow (dvd_trans hqd hinit)
  have hql : q=l := prime_divisor_prime_power_eq hq hl (hc ▸ hqc)
  obtain ⟨r,hr,hrD,_,ho⟩ := actual_signed_prime_power_channel hA hB hcop hg hpg hpo hp.isPrimePow
  have hrc : r∣c := hr.dvd_of_dvd_pow (he ▸ hrD)
  have hrl : r=l := prime_divisor_prime_power_eq hr hl (hc ▸ hrc)
  have hrq : r=q := hrl.trans hql.symm
  have hh := initial_sum_prime_order_one hq hcop hqd
  clear hrl hql
  subst r
  letI : Fact q.Prime := ⟨hq⟩
  exact hp.ne_one (ho.symm.trans hh)

/-- The additive original equation excludes the entire sector c prime
power, both original positive bases at least two, and the original
x,y share an odd prime. No assumption on the parity of gcd(x,y). -/
theorem actual_prime_power_output_common_odd_exclusion
    {a b c x y z l s p : ℕ} (ha : 2≤a) (hb : 2≤b)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : c=l^s) (hl : l.Prime)
    (hp : p.Prime) (hpo : Odd p) (hpx : p∣x) (hpy : p∣y)
    (hab : a.Coprime b) : a^x+b^y≠c^z := by
  obtain ⟨u,hu⟩ := hpx
  obtain ⟨v,hv⟩ := hpy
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
  have hA : 2≤a^u := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤u by omega))
  have hB : 2≤b^v := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤v by omega))
  intro he
  have hEq : (a^u)^p+(b^v)^p=c^z := by
    rw [←pow_mul,←pow_mul,mul_comm u p,mul_comm v p,←hu,←hv]
    exact he
  exact prime_power_sum_excluded_of_common_odd hA hB hc hl hz hpo hp hpo (dvd_refl p)
    ((hab.pow_left _).pow_right _) hEq

#print axioms prime_divisor_prime_power_eq
#print axioms prime_power_sum_excluded_of_common_odd
#print axioms actual_prime_power_output_common_odd_exclusion
end ATK.BealSignedSumSpectrum
