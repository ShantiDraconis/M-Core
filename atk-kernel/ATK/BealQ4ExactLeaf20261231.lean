import ATK.BealQ4EvenLifts
import ATK.BealQ4UnifiedPrimeSupport20261231

namespace ATK.BealFermatDescent

/-- All previous conditions retained: the new independent support condition
is conjoined with the even-lift constraint, not substituted for it. -/
def ExclusaoResidualDescidaQ4ExactLeaf : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z →
    Q4UnifiedPrimeRestriction a b c x y z → a^x+b^y ≠ c^z

/-- Replay of the exact existing terminal leaf in both directions. -/
theorem residual_even_lift_iff_exact_leaf :
    ExclusaoResidualDescidaQ4ExactEvenLift ↔ ExclusaoResidualDescidaQ4ExactLeaf := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel
      (q4_unified_prime_restriction_of_solution ha hb hab hEq) hEq

/-- The actual original residual producer is recovered without new premises. -/
theorem descent_iff_exact_leaf :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaQ4ExactLeaf :=
  residual_descida_iff_q4_filtered.trans
    (residual_q4_iff_exactFourthNonresidue.trans
    (residual_fourth_nonresidue_iff_factor.trans
    (residual_factor_iff_eighth.trans
    (residual_eighth_iff_second.trans
    (residual_second_iff_third.trans
    (residual_third_iff_both_third.trans
    (residual_both_third_iff_odd_cubic.trans
    (residual_odd_cubic_iff_prime_five.trans
    (residual_prime_five_iff_even_lift.trans residual_even_lift_iff_exact_leaf)))))))))

#print axioms descent_iff_exact_leaf

/-- Strict residual-domain reduction, not a counterexample to Beal.
The tuple (17,80,81;4,3,3) satisfies every old filter and basic
arithmetic condition but violates the new necessary prime support. -/
theorem strict_residual_domain_example :
    (0 < (17:ℕ) ∧ 0 < (80:ℕ) ∧ 0 < (81:ℕ) ∧ 2 < (4:ℕ) ∧ 2 < (3:ℕ) ∧ 2 < (3:ℕ)) ∧
    (¬ 3∣Nat.gcd 4 (Nat.gcd 3 3) ∧ ¬ 4∣Nat.gcd 4 (Nat.gcd 3 3)) ∧
    (¬ (4∣(4:ℕ) ∧ 4∣(3:ℕ) ∧ 2∣(3:ℕ)) ∧
     ¬ (4∣(4:ℕ) ∧ 2∣(3:ℕ) ∧ 4∣(3:ℕ)) ∧
     ¬ (2∣(4:ℕ) ∧ 4∣(3:ℕ) ∧ 4∣(3:ℕ))) ∧
    Nat.Coprime 17 80 ∧ Q4PrimeRestriction 17 80 4 3 3 ∧
    Q4CubicExactRestrictionFourthNonresidue 17 80 81 4 3 3 ∧
    Q4CubicEighthRestriction 17 80 81 4 3 3 ∧
    Q4CubicBothThirdRestriction 17 80 81 4 3 3 ∧
    Q4OddCubicRestriction 17 80 81 4 3 3 ∧
    Q4PrimeFiveRestriction 17 80 81 4 3 3 ∧
    Q4EvenLiftRestriction 17 80 81 4 3 3 ∧
    ¬ Q4UnifiedPrimeRestriction 17 80 81 4 3 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ _
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(17:ℕ)) h.2.2.2)
    · exact False.elim ((by decide : ¬4∣(3:ℕ)) h.1)
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(17:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(17:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(17:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · have hV : v=1 := by omega
      have hW : w=1 := by omega
      subst v; subst w
      unfold Q4OddCubicSignature
      decide
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · unfold Q4PrimeFiveSignature
      decide
    · omega
  · intro u v w hu hv hw hve hwe
    constructor <;> intro h <;> omega
  · intro h
    have hs := (h 1 1 1 (by decide) (by decide) (by decide)).1 (by decide)
    exact ((hs 17 (by decide)).1 (by decide) (by decide) (by decide)) (by decide)

#print axioms residual_even_lift_iff_exact_leaf
#print axioms strict_residual_domain_example
end ATK.BealFermatDescent
