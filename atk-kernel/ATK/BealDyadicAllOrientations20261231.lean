import ATK.BealDyadicSumRamification20261231

namespace ATK.BealDyadicAllOrientations
open ATK.BealFermatDescent ATK.BealGeneralDyadicRamification ATK.BealDyadicSumRamification

theorem dyadic_even_output_prime_forced
    {a b c p k : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hpo : Odd p) (hk : 2≤k)
    (hn : ¬2^(k+2)∣p-1) (hc2 : c%2=0)
    (hab : a.Coprime b) (he : a^p+b^p=c^(2^k)) : p∣c := by
  by_contra hpc
  exact hn (dyadic_sum_unramified_prime_congruence ha hb hp hpo hk hc2 hab hpc he)

/-- Exact output route across all original positive exponents. -/
theorem divisible_dyadic_output_forces_prime
    {a b c x y z p k : ℕ} (ha : 0<a) (hb : 0<b) (hz : 0<z)
    (hp : p.Prime) (hpo : Odd p) (hk : 2≤k)
    (hn : ¬2^(k+2)∣p-1) (hceven : 2∣c)
    (hpx : p∣x) (hpy : p∣y) (hqz : 2^k∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : p∣c := by
  obtain ⟨r,hr⟩ := hpx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hqz
  have hv0 : v≠0 := by intro h; rw [h,mul_zero] at hv; omega
  have hC2 : (c^v)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp hceven,zero_pow hv0,Nat.zero_mod]
  have hnew : (a^r)^p+(b^u)^p=(c^v)^(2^k) := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r p,mul_comm u p,mul_comm v (2^k),←hr,←hu,←hv]
    exact he
  exact hp.dvd_of_dvd_pow (dyadic_even_output_prime_forced
    (pow_pos ha _) (pow_pos hb _) hp hpo hk hn hC2 (Nat.Coprime.pow _ _ hab) hnew)

/-- B8 primitive square output: when p ≡ 3 mod4 and output even,
ramification of p is necessary. The stronger mod8 gate applies at 4|c. -/
theorem square_even_output_prime_forced
    {a b c p : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hpo : Odd p)
    (hn : ¬4∣p-1) (hc2 : c%2=0)
    (hab : a.Coprime b) (he : a^p+b^p=c^2) : p∣c := by
  by_contra hpc
  exact hn (square_sum_unramified_prime_mod4 ha hb hp hpo hc2 hab hpc he)

theorem square_four_output_prime_forced
    {a b c p : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hpo : Odd p)
    (hn : ¬8∣p-1) (hc4 : 4∣c)
    (hab : a.Coprime b) (he : a^p+b^p=c^2) : p∣c := by
  by_contra hpc
  exact hn (square_sum_unramified_prime_mod8 ha hb hp hpo hc4 hab hpc he)

def DyadicOutputRamificationRestriction (a b c x y z : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p → 2≤k → (¬2^(k+2)∣p-1) →
    ((p∣x ∧ p∣y ∧ 2^k∣z ∧ 2∣c) → p∣c)

theorem dyadic_output_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hz : 0<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    DyadicOutputRamificationRestriction a b c x y z := by
  intro p k hp hpo hk hn
  rintro ⟨hpx,hpy,hqz,h2⟩
  exact divisible_dyadic_output_forces_prime ha hb hz hp hpo hk hn h2 hpx hpy hqz hab he

def ExclusaoResidualDescidaDyadicAllOrientations : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) → Nat.Coprime a b →
    Q4PrimeRestriction a b x y z →
    DyadicPrimeRamificationRestriction a b x y z →
    DyadicOutputRamificationRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_dyadic_iff_all_orientations :
    ExclusaoResidualDescidaDyadic ↔ ExclusaoResidualDescidaDyadicAllOrientations := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy he
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy
      (dyadic_output_restriction_of_solution ha hb (by omega) hab he) he

theorem beal_iff_dyadic_all_orientations :
    ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualDescidaDyadicAllOrientations :=
  beal_iff_dyadic_ramification.trans residual_dyadic_iff_all_orientations

#print axioms dyadic_even_output_prime_forced
#print axioms divisible_dyadic_output_forces_prime
#print axioms square_even_output_prime_forced
#print axioms square_four_output_prime_forced
#print axioms dyadic_output_restriction_of_solution
#print axioms residual_dyadic_iff_all_orientations
#print axioms beal_iff_dyadic_all_orientations
end ATK.BealDyadicAllOrientations
