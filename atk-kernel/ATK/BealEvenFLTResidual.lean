import ATK.DarmonMerelEvenFLT
import ATK.BealFermatRegular

/-! Unconditional removal of infinite exponent families from the actual regular residual.
No full Beal or full Darmon–Merel witness is claimed. -/
namespace ATK.BealEvenFLTResidual
open ATK.Conditional.Beal ATK.BealFermatRegular ATK.DarmonMerelEvenFLT
  ATK.BealDarmonMerel ATK.DarmonMerelReducao ATK.BealPartial ATK.BealReduction

def KnownPrime (d : ℕ) : Prop :=
  d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19

theorem dmSq_twice_known {d : ℕ} (hd : KnownPrime d) : DMSq (2*d) :=
  dmSq_even_of_flt (by unfold KnownPrime at hd; omega) (flt_regulares hd)

/-- Genuine primitive exclusion whenever two left exponents are multiples of 2d
and the right exponent is even, for each of the six certified Fermat exponents. -/
theorem sem_solucao_even_known {a b c x y z d : ℕ} (hd : KnownPrime d)
    (hx : 2*d ∣ x) (hy : 2*d ∣ y) (hz : 2 ∣ z)
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    a^x + b^y ≠ c^z := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨t, rfl⟩ := hz
  intro h
  apply dmSq_twice_known hd (a^r) (b^s) (c^t) (pow_pos ha r) (pow_pos hb s)
    (Nat.Coprime.pow r s hab)
  simpa [← pow_mul, mul_comm r (2*d), mul_comm s (2*d), mul_comm t 2] using h

theorem beal_even_known {d x y z : ℕ} (hd : KnownPrime d)
    (hx : 2*d ∣ x) (hy : 2*d ∣ y) (hz : 2 ∣ z) (hx0 : 0 < x) (hy0 : 0 < y) :
    BealFor x y z := by
  intro a b c ha hb _ heq
  by_cases hab : Nat.Coprime a b
  · exact absurd heq (sem_solucao_even_known hd hx hy hz ha hb hab)
  · obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
    exact ⟨p, hp, hpa, hpb, primo_ab_divide_c hp hx0 hy0 heq hpa hpb⟩

def CoveredEvenKnown (x y z : ℕ) : Prop :=
  ∃ d, KnownPrime d ∧ 2*d ∣ x ∧ 2*d ∣ y ∧ 2 ∣ z

def ExclusaoResidualEvenKnown : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 5 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 7 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 11 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 13 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 17 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 19 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) →
    ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) → ¬ (6 ∣ x ∧ 6 ∣ y ∧ 2 ∣ z) →
    ¬ CoveredEvenKnown x y z →
    Nat.Coprime a b → a ^ x + b ^ y ≠ c ^ z

theorem regular_iff_even_known : ExclusaoResidualRegular ↔ ExclusaoResidualEvenKnown := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 _ hab
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hab
    by_cases hv : CoveredEvenKnown x y z
    · obtain ⟨d, hd, hx', hy', hz'⟩ := hv
      exact sem_solucao_even_known hd hx' hy' hz' ha hb hab
    · exact h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv hab

theorem beal_iff_residual_even_known : BealConjectureQ ↔ ExclusaoResidualEvenKnown :=
  beal_iff_residual_regular.trans regular_iff_even_known

theorem new_example : BealFor 10 10 4 :=
  beal_even_known (d := 5) (by unfold KnownPrime; decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- Verify that this signature was outside the earlier unconditional families.
theorem new_example_outside_regular :
    (∀ d ∈ [3,4,5,7,11,13,17,19], ¬ d ∣ Nat.gcd 10 (Nat.gcd 10 4)) ∧
    ¬ (4 ∣ 10 ∧ 4 ∣ 10 ∧ 2 ∣ 4) ∧ ¬ (4 ∣ 10 ∧ 2 ∣ 10 ∧ 4 ∣ 4) ∧
    ¬ (2 ∣ 10 ∧ 4 ∣ 10 ∧ 4 ∣ 4) ∧ ¬ (6 ∣ 10 ∧ 6 ∣ 10 ∧ 2 ∣ 4) ∧
    CoveredEvenKnown 10 10 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, 5, ?_, by decide, by decide, by decide⟩
  unfold KnownPrime; decide

end ATK.BealEvenFLTResidual
#print axioms ATK.BealEvenFLTResidual.dmSq_twice_known
#print axioms ATK.BealEvenFLTResidual.sem_solucao_even_known
#print axioms ATK.BealEvenFLTResidual.beal_even_known
#print axioms ATK.BealEvenFLTResidual.beal_iff_residual_even_known
#print axioms ATK.BealEvenFLTResidual.new_example
#print axioms ATK.BealEvenFLTResidual.new_example_outside_regular
