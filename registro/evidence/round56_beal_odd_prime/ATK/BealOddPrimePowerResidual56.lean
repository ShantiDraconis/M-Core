import ATK.BealOddPrimePower56
import ATK.BealPowerTwoResidual
namespace ATK.BealOddPrimePowerResidual56
open ATK.Conditional.Beal ATK.BealEvenFLTResidual ATK.BealPowerTwoResidual
open ATK.BealOddPrimePower56

def CoveredOddPrimePower (a b x y z : ℕ) : Prop :=
  (∃ p l d : ℕ, Nat.Prime p ∧ 2<p ∧ 0<l ∧ a=p^l ∧ 2≤d ∧ 2*d ∣ y ∧ 2*d ∣ z) ∨
  (∃ p l d : ℕ, Nat.Prime p ∧ 2<p ∧ 0<l ∧ b=p^l ∧ 2≤d ∧ 2*d ∣ x ∧ 2*d ∣ z)

theorem covered_no_primitive {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : Nat.Coprime a b)
    (hcov : CoveredOddPrimePower a b x y z) : a^x+b^y ≠ c^z := by
  rcases hcov with ⟨p,l,d,hp,hp2,hl,rfl,hd,hy,hz⟩ | ⟨p,l,d,hp,hp2,hl,rfl,hd,hx,hz⟩
  · exact no_odd_prime_power_shared_even hp hp2 hl hb hc hab hd hy hz
  · intro he
    exact no_odd_prime_power_shared_even (x:=y) (y:=x) (z:=z) hp hp2 hl ha hc hab.symm hd hx hz
      (by rwa [add_comm])

def ExclusaoResidualOddPrimePower : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 5 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 7 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 11 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 13 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 17 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 19 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) →
    ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) → ¬ (6 ∣ x ∧ 6 ∣ y ∧ 2 ∣ z) →
    ¬ CoveredEvenKnown x y z →
    ¬ CoveredPowerTwo a b x y z →
    ¬ CoveredOddPrimePower a b x y z →
    Nat.Coprime a b → a ^ x + b ^ y ≠ c ^ z

theorem residual_power_two_iff_odd_prime_power :
    ExclusaoResidualPowerTwo ↔ ExclusaoResidualOddPrimePower := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv htwo _ hab
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv htwo hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv htwo hab
    by_cases hcov : CoveredOddPrimePower a b x y z
    · exact covered_no_primitive ha hb hc hab hcov
    · exact h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv htwo hcov hab

theorem beal_iff_residual_odd_prime_power : BealConjecture ↔ ExclusaoResidualOddPrimePower :=
  beal_iff_residual_power_two.trans residual_power_two_iff_odd_prime_power

theorem original_consumer (h : ExclusaoResidualOddPrimePower) :
    ATK.BealFermatDescent.ExclusaoResidualDescida :=
  ATK.BealPowerTwoResidual.original_consumer (residual_power_two_iff_odd_prime_power.mpr h)

theorem new_family (l b c : ℕ) (hl : 0<l) (hb : 0<b) (hc : 0<c)
    (hab : Nat.Coprime (3^l) b) : (3^l)^3+b^4 ≠ c^4 :=
  new_prime_power_family 3 l b c 3 (by decide) (by decide) hl hb hc hab

theorem outside_power_two (l b : ℕ) (hl : 0<l) : ¬ CoveredPowerTwo (3^l) b 3 4 4 := by
  intro h
  rcases h with ⟨⟨k,hk,he⟩,_,_⟩ | ⟨_,hx,_⟩
  · have hod : Odd (3^l) := (show Odd (3:ℕ) by decide).pow
    have hd : 2 ∣ 3^l := by rw [he]; exact dvd_pow_self _ hk.ne'
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hod)) hd
  · norm_num at hx

theorem new_signature_outside (l b : ℕ) (hl : 0<l) :
    (∀ d ∈ [3,4,5,7,11,13,17,19], ¬ d ∣ Nat.gcd 3 (Nat.gcd 4 4)) ∧
    ¬ (4 ∣ 3 ∧ 4 ∣ 4 ∧ 2 ∣ 4) ∧ ¬ (4 ∣ 3 ∧ 2 ∣ 4 ∧ 4 ∣ 4) ∧
    ¬ (2 ∣ 3 ∧ 4 ∣ 4 ∧ 4 ∣ 4) ∧ ¬ (6 ∣ 3 ∧ 6 ∣ 4 ∧ 2 ∣ 4) ∧
    ¬ CoveredEvenKnown 3 4 4 ∧ ¬ CoveredPowerTwo (3^l) b 3 4 4 ∧
    CoveredOddPrimePower (3^l) b 3 4 4 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,
    outside_power_two l b hl,Or.inl ⟨3,l,2,by decide,by decide,hl,rfl,by decide,by decide,by decide⟩⟩
  rintro ⟨d,hd,hdx,_,_⟩
  have hd5 : 5 ≤ d := by unfold KnownPrime at hd; omega
  have hh := Nat.le_of_dvd (by decide : 0<3) hdx
  omega

#print axioms covered_no_primitive
#print axioms residual_power_two_iff_odd_prime_power
#print axioms beal_iff_residual_odd_prime_power
#print axioms original_consumer
#print axioms new_family
#print axioms outside_power_two
#print axioms new_signature_outside
end ATK.BealOddPrimePowerResidual56
