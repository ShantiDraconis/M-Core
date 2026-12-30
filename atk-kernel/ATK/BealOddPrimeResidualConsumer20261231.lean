import ATK.BealOddPrimeCyclotomicSupport20261231

namespace ATK.BealOddPrimeResidualConsumer
open ATK.BealFermatDescent ATK.BealOddPrimeValuation
open ATK.BealOddPrimeCyclotomicSupport

def PrimeChannel (a p : ℕ) : Prop :=
  ∃ l : ℕ, l.Prime ∧ l∣a ∧ p∣l-1 ∧ l≠p

/-- Exact original uncompressed exponents: both difference orientations have
a nonramified prime channel in the single-exponent base. -/
def OddPrimeRestriction (a b c x y z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ((p∣y ∧ p∣z) → PrimeChannel a p) ∧
    ((p∣x ∧ p∣z) → PrimeChannel b p)

/-- The forced channel can be transported to every multiple of the repeated
prime by absorption into bases, preserving primitive coprimality. -/
theorem odd_prime_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    OddPrimeRestriction a b c x y z := by
  intro p hp hodd
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hnew : a^x+(b^u)^p=(c^v)^p := by
      rw [←pow_mul,←pow_mul,mul_comm u p,mul_comm v p,←hu,←hv]
      exact he
    exact repeated_prime_support hp hodd hx ha (pow_pos hb _) (hab.pow_right u) hnew
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hnew : b^y+(a^u)^p=(c^v)^p := by
      rw [←pow_mul,←pow_mul,mul_comm u p,mul_comm v p,←hu,←hv, add_comm]
      exact he
    exact repeated_prime_support hp hodd hy hb (pow_pos ha _) (hab.symm.pow_right u) hnew

/-- Exact strengthened original primitive residual after the unconditional
repeated-prime support restriction; all other original assumptions retained. -/
def ExclusaoResidualDescidaOddPrime : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬3∣Nat.gcd x (Nat.gcd y z) → ¬4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) → ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → OddPrimeRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_iff_odd_prime : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaOddPrime := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab he
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab
      (odd_prime_restriction_of_solution ha hb (by omega) (by omega) hab he) he

theorem beal_iff_odd_prime_residual : ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualDescidaOddPrime :=
  beal_iff_residual_descida.trans residual_iff_odd_prime

#print axioms odd_prime_restriction_of_solution
#print axioms residual_iff_odd_prime
#print axioms beal_iff_odd_prime_residual
end ATK.BealOddPrimeResidualConsumer
