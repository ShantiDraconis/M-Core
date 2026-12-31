import ATK.BealQ4CubicLiftSupport20261231
namespace ATK.BealFermatDescent
open Classical

/-- Nonzero consecutive integral powers have a gap strictly greater
than one at every order at least two. -/
theorem power_gap_gt_one {b n : ℕ} (hb : 0<b) (hn : 2≤n) :
    b^n+1 < (b+1)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    norm_num [pow_two]
    nlinarith
  | succ k ih =>
    rw [show 2+(k+1)=2+k+1 by omega,pow_succ,pow_succ]
    have h₁ : b^ (2+k)+2 ≤ (b+1)^(2+k) := by omega
    have h₂ := Nat.mul_le_mul_right (b+1) h₁
    nlinarith [pow_pos hb (2+k)]

theorem consecutive_equal_powers_impossible {b c n : ℕ} (hb : 0<b) (hn : 2≤n) :
    1+b^n ≠ c^n := by
  intro he
  have hbc : b<c := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h n
    omega
  have hgap := power_gap_gt_one hb hn
  have hc := Nat.pow_le_pow_left (show b+1≤c by omega) n
  omega

/-- A unit summand forces the two other exponents to be coprime.
Otherwise a common order reduces to consecutive nonzero powers. -/
theorem unit_summand_exponents_coprime {b c y z : ℕ} (hb : 0<b)
    (he : 1+b^y=c^z) : Nat.Coprime y z := by
  by_contra hc
  have hg : 2≤Nat.gcd y z := by
    have hn : Nat.gcd y z ≠ 1 := hc
    by_contra! hl
    have hz : Nat.gcd y z=0 := by omega
    have h := Nat.gcd_eq_zero_iff.mp hz
    simp [h.1,h.2] at he
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left y z
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right y z
  have he' : 1+(b^u)^(Nat.gcd y z)=(c^v)^(Nat.gcd y z) := by
    rw [←pow_mul,←pow_mul,mul_comm u,mul_comm v,←hu,←hv]
    exact he
  exact consecutive_equal_powers_impossible (pow_pos hb _) hg he'

/-- The output base cannot be one in a positive generalized-Fermat tuple. -/
theorem output_base_ne_one {a b c x y z : ℕ} (ha : 0<a) (hb : 0<b)
    (he : a^x+b^y=c^z) : c≠1 := by
  intro hc
  rw [hc,one_pow] at he
  have h₁ := pow_pos ha x
  have h₂ := pow_pos hb y
  omega

/-- Actual Beal solutions have no two unit summands, and a unit summand
preserves a genuinely coprime pair of exponents in the residual. -/
def UnitBaseRestriction (a b c x y z : ℕ) : Prop :=
  c≠1 ∧ (a=1 → Nat.Coprime y z) ∧ (b=1 → Nat.Coprime x z)

theorem unit_base_restriction_of_solution {a b c x y z : ℕ} (ha : 0<a) (hb : 0<b)
    (he : a^x+b^y=c^z) : UnitBaseRestriction a b c x y z := by
  refine ⟨output_base_ne_one ha hb he,?_,?_⟩
  · intro h
    rw [h,one_pow] at he
    exact unit_summand_exponents_coprime hb he
  · intro h
    rw [h,one_pow,add_comm] at he
    exact unit_summand_exponents_coprime ha he

/-- No residual solution is discarded: the new exact domain retains
every previous filter and the unit-base restriction. -/
def ExclusaoResidualDescidaQ4ExactUnitSupport : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z → Q4UnifiedPrimeRestriction a b c x y z →
    Q4CubicLiftSupportRestriction a b c x y z →
    UnitBaseRestriction a b c x y z → a^x+b^y ≠ c^z

theorem exact_lift_support_iff_unit_support :
    ExclusaoResidualDescidaQ4ExactLiftSupport ↔ ExclusaoResidualDescidaQ4ExactUnitSupport := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls
      (unit_base_restriction_of_solution ha hb hEq) hEq

#print axioms power_gap_gt_one
#print axioms consecutive_equal_powers_impossible
#print axioms unit_summand_exponents_coprime
#print axioms output_base_ne_one
#print axioms unit_base_restriction_of_solution
#print axioms exact_lift_support_iff_unit_support
end ATK.BealFermatDescent
