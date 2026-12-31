import ATK.BealQ4ThreeNoncongruent20261231

namespace ATK.BealFermatDescent

def Q4OddEvenEvenExclusion (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u → 0<v → 0<w → 2∣v → 2∣w →
    ¬(x=4*u ∧ y=3*v ∧ z=3*w ∧ a%2=1) ∧
    ¬(y=4*u ∧ x=3*v ∧ z=3*w ∧ b%2=1)

theorem q4_odd_even_even_exclusion_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) : Q4OddEvenEvenExclusion a b c x y z := by
  intro u v w hu hv hw hve hwe
  constructor
  · rintro ⟨hx,hy,hz,ho⟩
    exact q4_odd_both_even_no_solution ha hb hc hu hv hw ho hab hve hwe
      (by rw [←hx,←hy,←hz]; exact he)
  · rintro ⟨hy,hx,hz,ho⟩
    exact q4_odd_both_even_no_solution hb ha hc hu hv hw ho hab.symm hve hwe
      (by rw [←hx,←hy,←hz,add_comm]; exact he)

def ExclusaoResidualDescidaQ4NoOddEvenEven : Prop :=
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
    Q4UnifiedPrimeRestriction a b c x y z →
    Q4CubicLiftSupportRestriction a b c x y z →
    Q4OddEvenEvenExclusion a b c x y z → a^x+b^y ≠ c^z

theorem lift_support_iff_no_odd_even_even :
    ExclusaoResidualDescidaQ4ExactLiftSupport ↔ ExclusaoResidualDescidaQ4NoOddEvenEven := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hLS _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hLS
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hLS hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hLS
      (q4_odd_even_even_exclusion_of_solution ha hb hc hab hEq) hEq

theorem descent_iff_no_odd_even_even : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaQ4NoOddEvenEven :=
  descent_iff_lift_support.trans lift_support_iff_no_odd_even_even

/-- All previous filters admit the tuple (1,60,97;4,6,6), including the
prime-to-nonsquare output sieve since -1 has a square root modulo 97.
The new independent infinite descent excludes the entire branch. -/
theorem strict_odd_even_even_residual_example :
    (0 < (1:ℕ) ∧ 0 < (60:ℕ) ∧ 0 < (97:ℕ) ∧ 2 < (4:ℕ) ∧ 2 < (6:ℕ) ∧ 2 < (6:ℕ)) ∧
    (¬ 3∣Nat.gcd 4 (Nat.gcd 6 6) ∧ ¬ 4∣Nat.gcd 4 (Nat.gcd 6 6)) ∧
    (¬ (4∣(4:ℕ) ∧ 4∣(6:ℕ) ∧ 2∣(6:ℕ)) ∧
     ¬ (4∣(4:ℕ) ∧ 2∣(6:ℕ) ∧ 4∣(6:ℕ)) ∧
     ¬ (2∣(4:ℕ) ∧ 4∣(6:ℕ) ∧ 4∣(6:ℕ))) ∧
    Nat.Coprime 1 60 ∧ Q4PrimeRestriction 1 60 4 6 6 ∧
    Q4CubicExactRestrictionFourthNonresidue 1 60 97 4 6 6 ∧
    Q4CubicEighthRestriction 1 60 97 4 6 6 ∧
    Q4CubicBothThirdRestriction 1 60 97 4 6 6 ∧
    Q4OddCubicRestriction 1 60 97 4 6 6 ∧
    Q4PrimeFiveRestriction 1 60 97 4 6 6 ∧
    Q4EvenLiftRestriction 1 60 97 4 6 6 ∧
    Q4UnifiedPrimeRestriction 1 60 97 4 6 6 ∧
    Q4CubicLiftSupportRestriction 1 60 97 4 6 6 ∧
    ¬ Q4OddEvenEvenExclusion 1 60 97 4 6 6 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ _
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · exact False.elim ((by decide : ¬4∣(6:ℕ)) h.1)
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · have hV : v=2 := by omega
      have hW : w=2 := by omega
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
    constructor <;> intro h
    · decide
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · intro p hp
      refine ⟨fun _ _ _ => hp.not_dvd_one, ?_⟩
      intro h3 _
      exact False.elim ((by decide : ¬3∣(1:ℕ)) h3)
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · refine ⟨fun h3 => False.elim ((by decide : ¬3∣(1:ℕ)) h3),
        fun h3 => False.elim ((by decide : ¬3∣(1:ℕ)) h3), ?_⟩
      intro h3 hv p hp hns hpd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 97)).mp hpd with h1|h97
      · exact hp.ne_one h1
      · subst p
        exact hns 22 (by decide)
    · omega
  · intro h
    exact (h 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1 (by decide)

#print axioms q4_odd_even_even_exclusion_of_solution
#print axioms lift_support_iff_no_odd_even_even
#print axioms descent_iff_no_odd_even_even
#print axioms strict_odd_even_even_residual_example

end ATK.BealFermatDescent
