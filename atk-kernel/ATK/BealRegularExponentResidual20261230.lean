import ATK.BealUnitBaseResidual20261230
import ATK.FermatDezessete
import ATK.FltRegular.FltRegular
namespace ATK.BealFermatDescent
open Classical ATK.BealPartial

/-- Every common odd regular prime exponent is excluded by the recovered
native FLT producer. The regularity hypotheses are attached only to the
parameter p, not to the candidate Beal solution. -/
theorem regular_prime_common_exponent_excluded {p a b c x y z : ℕ}
    (hp : p.Prime) (hreg : IsRegularPrime p) (hodd : p≠2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : p∣Nat.gcd x (Nat.gcd y z)) : a^x+b^y≠c^z := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hx,hyz⟩ := Nat.dvd_gcd_iff.mp h
  obtain ⟨hy,hz⟩ := Nat.dvd_gcd_iff.mp hyz
  exact sem_solucao_de_flt_divisor (flt_regular hreg hodd) hx hy hz ha hb hc

theorem seventeen_common_exponent_excluded {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : 17∣Nat.gcd x (Nat.gcd y z)) : a^x+b^y≠c^z :=
  regular_prime_common_exponent_excluded (by decide) ATK.FermatDezessete.regular_dezessete (by decide) ha hb hc h

/-- A genuine solution cannot have an odd regular divisor of the exponent
gcd. In particular 17 is excluded unconditionally in the native kernel. -/
def RegularExponentRestriction (x y z : ℕ) : Prop :=
  (¬17∣Nat.gcd x (Nat.gcd y z)) ∧
    ∀ p : ℕ, p.Prime → IsRegularPrime p → p≠2 → ¬ p∣Nat.gcd x (Nat.gcd y z)

theorem regular_exponent_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : a^x+b^y=c^z) :
    RegularExponentRestriction x y z := by
  exact ⟨fun h => seventeen_common_exponent_excluded ha hb hc h he,
    fun p hp hreg hodd h => regular_prime_common_exponent_excluded hp hreg hodd ha hb hc h he⟩

/-- All earlier restrictions remain, plus the exact recovered FLT support. -/
def ExclusaoResidualDescidaQ4ExactRegularSupport : Prop :=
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
    UnitBaseRestriction a b c x y z → RegularExponentRestriction x y z → a^x+b^y ≠ c^z

theorem unit_support_iff_regular_support :
    ExclusaoResidualDescidaQ4ExactUnitSupport ↔ ExclusaoResidualDescidaQ4ExactRegularSupport := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hls hu
      (regular_exponent_restriction_of_solution ha hb hc hEq) hEq

theorem descent_iff_regular_support :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaQ4ExactRegularSupport :=
  descent_iff_lift_support.trans (exact_lift_support_iff_unit_support.trans unit_support_iff_regular_support)

/-- Concrete strictness of the regular-divisor filter relative to every
previous arithmetic restriction. The tuple is not claimed to solve the
equation; it witnesses strict domain reduction. -/
theorem strict_regular_residual_domain_example :
    (0<(2:ℕ) ∧ 0<(3:ℕ) ∧ 0<(5:ℕ) ∧ 2<(17:ℕ)) ∧
    (¬3∣Nat.gcd 17 (Nat.gcd 17 17) ∧ ¬4∣Nat.gcd 17 (Nat.gcd 17 17)) ∧
    (¬(4∣(17:ℕ) ∧ 4∣(17:ℕ) ∧ 2∣(17:ℕ)) ∧
     ¬(4∣(17:ℕ) ∧ 2∣(17:ℕ) ∧ 4∣(17:ℕ)) ∧
     ¬(2∣(17:ℕ) ∧ 4∣(17:ℕ) ∧ 4∣(17:ℕ))) ∧
    Nat.Coprime 2 3 ∧ Q4PrimeRestriction 2 3 17 17 17 ∧
    Q4CubicExactRestrictionFourthNonresidue 2 3 5 17 17 17 ∧
    Q4CubicEighthRestriction 2 3 5 17 17 17 ∧
    Q4CubicBothThirdRestriction 2 3 5 17 17 17 ∧
    Q4OddCubicRestriction 2 3 5 17 17 17 ∧
    Q4PrimeFiveRestriction 2 3 5 17 17 17 ∧
    Q4EvenLiftRestriction 2 3 5 17 17 17 ∧
    Q4UnifiedPrimeRestriction 2 3 5 17 17 17 ∧
    Q4CubicLiftSupportRestriction 2 3 5 17 17 17 ∧
    UnitBaseRestriction 2 3 5 17 17 17 ∧
    ¬ RegularExponentRestriction 17 17 17 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p _ _
    constructor <;> intro h
    all_goals exact False.elim ((by decide : ¬4∣(17:ℕ)) h.1)
  · intro u v w hu
    constructor <;> intro h <;> omega
  · intro u v w hu
    constructor <;> intro h <;> omega
  · intro u v w hu
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw hve hwe
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · intro u v w hu hv hw
    constructor <;> intro h <;> omega
  · unfold UnitBaseRestriction
    decide
  · intro h
    exact h.1 (by decide)

#print axioms strict_regular_residual_domain_example
#print axioms regular_prime_common_exponent_excluded
#print axioms seventeen_common_exponent_excluded
#print axioms regular_exponent_restriction_of_solution
#print axioms unit_support_iff_regular_support
#print axioms descent_iff_regular_support
end ATK.BealFermatDescent
