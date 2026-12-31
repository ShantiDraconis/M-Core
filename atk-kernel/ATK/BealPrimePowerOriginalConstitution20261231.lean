import ATK.BealPrimePowerAllOrientations20261231
import ATK.BealDyadicAllOrientations20261231
import ATK.BealQ6CubicOriginalTransport20261231

namespace ATK.BealPrimePowerOriginalConstitution
open ATK.BealFermatDescent ATK.BealGeneralDyadicRamification ATK.BealDyadicAllOrientations
open ATK.BealPrimePowerAllOrientations ATK.BealQ6CubicOriginalTransport

/-- Exact transportation of the new prime-power hierarchy to arbitrary
positive original exponents, not only reduced signatures. -/
theorem input_prime_power_divisible_signature
    {a b c x y z p l k : ℕ} (ha : 0<a) (hb : 0<b) (hx : 0<x)
    (hp : p.Prime) (hl : l.Prime) (hk : 0<k)
    (hbase : l*(l-1)∣p-1) (hfail : ¬l^(k+1)*(l-1)∣p-1)
    (hla : l∣a) (hqx : l^k∣x) (hpy : p∣y) (hpz : p∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : p∣a := by
  obtain ⟨r,hr⟩ := hqx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hpz
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hnew : (a^r)^(l^k)+(b^u)^p=(c^v)^p := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r (l^k),mul_comm u p,mul_comm v p,←hr,←hu,←hv]
    exact he
  exact hp.dvd_of_dvd_pow (prime_power_difference_forces_ramification
    (pow_pos ha _) (pow_pos hb _) hp hl hk hbase hfail (dvd_pow hla hr0)
    (Nat.Coprime.pow _ _ hab) hnew)

theorem output_prime_power_divisible_signature
    {a b c x y z p l k : ℕ} (ha : 0<a) (hb : 0<b) (hz : 0<z)
    (hp : p.Prime) (hpo : Odd p) (hl : l.Prime) (hk : 0<k)
    (hbase : l*(l-1)∣p-1) (hfail : ¬l^(k+1)*(l-1)∣p-1)
    (hlc : l∣c) (hpx : p∣x) (hpy : p∣y) (hqz : l^k∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : p∣c := by
  obtain ⟨r,hr⟩ := hpx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hqz
  have hv0 : v≠0 := by intro h; rw [h,mul_zero] at hv; omega
  have hnew : (a^r)^p+(b^u)^p=(c^v)^(l^k) := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r p,mul_comm u p,mul_comm v (l^k),←hr,←hu,←hv]
    exact he
  exact hp.dvd_of_dvd_pow (prime_power_sum_forces_ramification
    (pow_pos ha _) (pow_pos hb _) hp hpo hl hk hbase hfail (dvd_pow hlc hv0)
    (Nat.Coprime.pow _ _ hab) hnew)

def PrimePowerRamificationRestriction (a b c x y z : ℕ) : Prop :=
  ∀ p l k : ℕ, p.Prime → Odd p → l.Prime → 0<k →
    l*(l-1)∣p-1 → (¬l^(k+1)*(l-1)∣p-1) →
    ((l^k∣x ∧ p∣y ∧ p∣z ∧ l∣a) → p∣a) ∧
    ((l^k∣y ∧ p∣x ∧ p∣z ∧ l∣b) → p∣b) ∧
    ((p∣x ∧ p∣y ∧ l^k∣z ∧ l∣c) → p∣c)

theorem prime_power_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    PrimePowerRamificationRestriction a b c x y z := by
  intro p l k hp hpo hl hk hbase hfail
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hqx,hpy,hpz,hla⟩
    exact input_prime_power_divisible_signature ha hb hx hp hl hk hbase hfail
      hla hqx hpy hpz hab he
  · rintro ⟨hqy,hpx,hpz,hlb⟩
    exact input_prime_power_divisible_signature hb ha hy hp hl hk hbase hfail
      hlb hqy hpx hpz hab.symm (by rw [add_comm]; exact he)
  · rintro ⟨hpx,hpy,hqz,hlc⟩
    exact output_prime_power_divisible_signature ha hb hz hp hpo hl hk hbase hfail
      hlc hpx hpy hqz hab he

/-- The new all-prime necessary condition subsumes the earlier cubic
condition pointwise. This removes one genuinely redundant gate, while
retaining the stronger dedicated dyadic hierarchy. -/
theorem prime_power_implies_cubic {a b c x y z : ℕ}
    (h : PrimePowerRamificationRestriction a b c x y z) :
    Q6CubicRestriction a b c x y z := by
  intro p hp hp6 hp9
  have hpo : Odd p := ⟨p/2,by omega⟩
  have hbase : 3*(3-1)∣p-1 := by
    change 6∣p-1
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hfail : ¬3^(1+1)*(3-1)∣p-1 := by
    change ¬18∣p-1
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  simpa using h p 3 1 hp hpo (by decide : Nat.Prime 3) (by decide) hbase hfail

theorem cubic_gate_redundant {a b c x y z : ℕ} :
    (PrimePowerRamificationRestriction a b c x y z ∧ Q6CubicRestriction a b c x y z) ↔
      PrimePowerRamificationRestriction a b c x y z :=
  ⟨And.left,fun h => ⟨h,prime_power_implies_cubic h⟩⟩

def ExclusaoResidualPrimePowerUnified : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) → Nat.Coprime a b →
    Q4PrimeRestriction a b x y z →
    DyadicPrimeRamificationRestriction a b x y z →
    DyadicOutputRamificationRestriction a b c x y z →
    PrimePowerRamificationRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_dyadic_iff_prime_power_unified :
    ExclusaoResidualDescidaDyadicAllOrientations ↔ ExclusaoResidualPrimePowerUnified := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout he
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout
      (prime_power_restriction_of_solution ha hb (by omega) (by omega) (by omega) hab he) he

theorem beal_iff_prime_power_unified :
    ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualPrimePowerUnified :=
  beal_iff_dyadic_all_orientations.trans residual_dyadic_iff_prime_power_unified

#print axioms input_prime_power_divisible_signature
#print axioms output_prime_power_divisible_signature
#print axioms prime_power_restriction_of_solution
#print axioms prime_power_implies_cubic
#print axioms cubic_gate_redundant
#print axioms residual_dyadic_iff_prime_power_unified
#print axioms beal_iff_prime_power_unified
end ATK.BealPrimePowerOriginalConstitution
