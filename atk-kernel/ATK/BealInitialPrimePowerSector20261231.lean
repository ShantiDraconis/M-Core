import ATK.BealThreeInitialProduct20261231
import ATK.BealPrimePowerSumSector20261231
namespace ATK.BealSignedSumSpectrum
open ATK.BealDifferenceLight
open scoped BigOperators

/-- Strengthening of the prime-power-base obstruction: if an actual
difference with a nontrivial odd shared divisor is a power of a prime,
the initial difference must be exactly one. There is no cancellation of
distinct labelled primes. -/
theorem prime_power_difference_initial_one {B C a x g l s p : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : a=l^s) (hl : l.Prime) (hx : 0<x)
    (hp : p.Prime) (hpo : Odd p) (hpg : p∣g)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C) (he : a^x+B^g=C^g) :
    C-B=1 := by
  have ha0 : 0<a := by rw [ha]; exact pow_pos hl.pos _
  have hsub : C^g-B^g=a^x := by omega
  have hinitial : C-B∣a^x := by rw [←hsub]; exact Nat.sub_dvd_pow_sub_pow C B g
  by_contra hn
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hn
  have hqa : q∣a := hq.dvd_of_dvd_pow (dvd_trans hqd hinitial)
  have hql : q=l := prime_divisor_prime_power_eq hq hl (ha ▸ hqa)
  obtain ⟨r,hr,hrD,_,ho⟩ := actual_prime_power_divisor_channel hB hBC (pow_pos ha0 _)
    (hcop.pow_left _) he hpo hp.isPrimePow hpg
  have hra : r∣a := hr.dvd_of_dvd_pow hrD
  have hrl : r=l := prime_divisor_prime_power_eq hr hl (ha ▸ hra)
  have hrq : r=q := hrl.trans hql.symm
  have hh := initial_difference_prime_order_one hq hBC hcopBC hqd
  clear hrl hql
  subst r
  letI : Fact q.Prime := ⟨hq⟩
  exact hp.ne_one (ho.symm.trans hh)

#print axioms prime_power_difference_initial_one
end ATK.BealSignedSumSpectrum

namespace ATK.BealSignedSumSpectrum
open ATK.BealDifferenceLight

/-- Exact original difference parameters in the prime-power sector.
The complementary powers are consecutive and the base prime is forced
into the congruence class 1 modulo the shared odd prime. -/
theorem actual_prime_power_difference_parameters
    {a b c x y z l s p : ℕ} (ha : a=l^s) (hl : l.Prime)
    (hb : 2≤b) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hp : p.Prime) (hpo : Odd p) (hpy : p∣y) (hpz : p∣z)
    (hab : a.Coprime b) (hbc : b.Coprime c) (he : a^x+b^y=c^z) :
    c^(z/p)-b^(y/p)=1 ∧ p∣l-1 ∧ 2*p+1≤l := by
  have ha0 : 0<a := by rw [ha]; exact pow_pos hl.pos _
  have hEq : a^x+(b^(y/p))^p=(c^(z/p))^p := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hpy,Nat.div_mul_cancel hpz]
    exact he
  have hu : 0 < y/p := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hpy
    rw [hh,zero_mul] at he
    omega
  have hB : 2≤b^(y/p) := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y/p by omega))
  have hBC : b^(y/p)<c^(z/p) := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh p
    have hpos := pow_pos ha0 x
    omega
  have hcop : a.Coprime (b^(y/p)) := hab.pow_right _
  have hcopBC : (b^(y/p)).Coprime (c^(z/p)) := (hbc.pow_left _).pow_right _
  have hOne := prime_power_difference_initial_one hB hBC ha hl hx hp hpo (dvd_refl p) hcop hcopBC hEq
  obtain ⟨r,hr,hrD,hmod,_⟩ := actual_prime_power_divisor_channel hB hBC (pow_pos ha0 _)
    (hcop.pow_left _) hEq hpo hp.isPrimePow (dvd_refl p)
  have hra := hr.dvd_of_dvd_pow hrD
  have hrl := prime_divisor_prime_power_eq hr hl (ha ▸ hra)
  have hd : p∣l-1 := hrl ▸ hmod
  exact ⟨hOne,hd,odd_order_prime_lower hp.one_lt hpo hl hd⟩

#print axioms actual_prime_power_difference_parameters
end ATK.BealSignedSumSpectrum
