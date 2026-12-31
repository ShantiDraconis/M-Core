import ATK.BealQ6CubicRamification20261231
import ATK.BealQ6CubicSumRamification20261231

namespace ATK.BealQ6CubicOriginalTransport
open ATK.BealFermatDescent ATK.BealQ6CubicRamification ATK.BealQ6CubicSumRamification

/-- Preserve original exponent parameters, not merely reduced signatures. -/
theorem input_cubic_divisible_signature
    {a b c x y z p : ℕ} (ha : 0<a) (hb : 0<b)
    (hx : 0<x) (hp : p.Prime) (hp6 : p%6=1) (hp9 : p%9=4 ∨ p%9=7)
    (h3 : 3∣a) (hqx : 3∣x) (hpy : p∣y) (hpz : p∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : p∣a := by
  obtain ⟨r,hr⟩ := hqx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hpz
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hnew : (a^r)^3+(b^u)^p=(c^v)^p := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r 3,mul_comm u p,mul_comm v p,←hr,←hu,←hv]
    exact he
  exact hp.dvd_of_dvd_pow (q6_cubic_forces_ramification (pow_pos ha _)
    (pow_pos hb _) hp hp6 hp9 (dvd_pow h3 hr0) (Nat.Coprime.pow _ _ hab) hnew)

theorem output_cubic_divisible_signature
    {a b c x y z p : ℕ} (ha : 0<a) (hb : 0<b)
    (hz : 0<z) (hp : p.Prime) (hp6 : p%6=1) (hp9 : p%9=4 ∨ p%9=7)
    (h3 : 3∣c) (hpx : p∣x) (hpy : p∣y) (hqz : 3∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : p∣c := by
  obtain ⟨r,hr⟩ := hpx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hqz
  have hv0 : v≠0 := by intro h; rw [h,mul_zero] at hv; omega
  have hnew : (a^r)^p+(b^u)^p=(c^v)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r p,mul_comm u p,mul_comm v 3,←hr,←hu,←hv]
    exact he
  exact hp.dvd_of_dvd_pow (q6_sum_cubic_forces_ramification (pow_pos ha _)
    (pow_pos hb _) hp hp6 hp9 (dvd_pow h3 hv0) (Nat.Coprime.pow _ _ hab) hnew)

def Q6CubicRestriction (a b c x y z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p%6=1 → (p%9=4 ∨ p%9=7) →
    ((3∣x ∧ p∣y ∧ p∣z ∧ 3∣a) → p∣a) ∧
    ((3∣y ∧ p∣x ∧ p∣z ∧ 3∣b) → p∣b) ∧
    ((p∣x ∧ p∣y ∧ 3∣z ∧ 3∣c) → p∣c)

theorem restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    Q6CubicRestriction a b c x y z := by
  intro p hp hp6 hp9
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h3,hpy,hpz,ha3⟩
    exact input_cubic_divisible_signature ha hb hx hp hp6 hp9 ha3 h3 hpy hpz hab he
  · rintro ⟨h3,hpx,hpz,hb3⟩
    exact input_cubic_divisible_signature hb ha hy hp hp6 hp9 hb3 h3 hpx hpz hab.symm
      (by rw [add_comm]; exact he)
  · rintro ⟨hpx,hpy,h3,hc3⟩
    exact output_cubic_divisible_signature ha hb hz hp hp6 hp9 hc3 hpx hpy h3 hab he

def ExclusaoResidualDescidaQ6Cubic : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) → Nat.Coprime a b →
    Q4PrimeRestriction a b x y z → Q6CubicRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_q4_filtered_iff_q6_cubic :
    ExclusaoResidualDescidaQ4Filtered ↔ ExclusaoResidualDescidaQ6Cubic := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 he
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4
      (restriction_of_solution ha hb (by omega) (by omega) (by omega) hab he) he

theorem beal_iff_q6_cubic :
    ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualDescidaQ6Cubic :=
  (beal_iff_residual_descida.trans residual_descida_iff_q4_filtered).trans
    residual_q4_filtered_iff_q6_cubic

#print axioms input_cubic_divisible_signature
#print axioms output_cubic_divisible_signature
#print axioms restriction_of_solution
#print axioms residual_q4_filtered_iff_q6_cubic
#print axioms beal_iff_q6_cubic
end ATK.BealQ6CubicOriginalTransport
