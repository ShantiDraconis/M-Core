import ATK.BealCrossValuationExclusions20261231
import ATK.BealSignedGcdProduct20261231
import ATK.Termos
namespace ATK.BealTransversalInitialConsumer
open scoped BigOperators
open ATK.BealSignedSumSpectrum

/-- Exact restrictions on original positive primitive inputs. Both the
initial-factor bound and the three independent valuation coordinates are
derived from the original equation, without assuming Beal. -/
def InitialProductRestriction (a b c x y : ℕ) : Prop :=
  2≤a → 2≤b → ∀ g : ℕ, Odd g → g∣x → g∣y →
    Nat.gcd c (a^(x/g)+b^(y/g)) *
      (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1)) ≤ c

def CrossValuationRestriction (a b c x y z : ℕ) : Prop :=
  ∀ g h k p q r : ℕ, Odd g → 0<h → 0<k →
    g∣x → g∣y → h∣y → h∣z → k∣x → k∣z →
    p.Prime → Odd p → q.Prime → Odd q → r.Prime → Odd r →
    p∣a^(x/g)+b^(y/g) → q∣c^(z/h)-b^(y/h) → r∣c^(z/k)-a^(x/k) →
    (z∣padicValNat p (a^(x/g)+b^(y/g))+padicValNat p g) ∧
    (x∣padicValNat q (c^(z/h)-b^(y/h))+padicValNat q h) ∧
    (y∣padicValNat r (c^(z/k)-a^(x/k))+padicValNat r k)

theorem initial_restrictions_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 2<x) (hy : 2<y) (hz : 2<z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a^x+b^y=c^z) :
    InitialProductRestriction a b c x y ∧ CrossValuationRestriction a b c x y z := by
  constructor
  · intro ha' hb' g hg hgx hgy
    have hxg : 0 < x/g := by
      apply Nat.pos_of_ne_zero
      intro hh
      have he := Nat.div_mul_cancel hgx
      rw [hh,zero_mul] at he
      omega
    have hyg : 0 < y/g := by
      apply Nat.pos_of_ne_zero
      intro hh
      have he := Nat.div_mul_cancel hgy
      rw [hh,zero_mul] at he
      omega
    have hA : 2≤a^(x/g) := ha'.trans (by simpa using Nat.pow_le_pow_right ha (show 1≤x/g by omega))
    have hB : 2≤b^(y/g) := hb'.trans (by simpa using Nat.pow_le_pow_right hb (show 1≤y/g by omega))
    have hEq : (a^(x/g))^g+(b^(y/g))^g=c^z := by
      rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hgx,Nat.div_mul_cancel hgy]
      exact he
    exact actual_signed_initial_gcd_bound hA hB hc (by omega) hg ((hab.pow_left _).pow_right _) hEq
  · intro g h k p q r hg hh hk hgx hgy hhy hhz hkx hkz hp hpo hq hqo hr hro hpd hqd hrd
    obtain ⟨hs,hd₁,hd₂⟩ := actual_three_orientation_initial_valuation hg hh hk
      hgx hgy hhy hhz hkx hkz hp hpo hq hqo hr hro hc ha hb hab hac hbc he hpd hqd hrd
    exact ⟨⟨_,hs.symm⟩,⟨_,hd₁.symm⟩,⟨_,hd₂.symm⟩⟩

/-- The remaining genuine witness has exactly the prior primitive
residual domain, narrowed by the two new integral restrictions. -/
def ExclusaoResidualInitialTransversal : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) → ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    InitialProductRestriction a b c x y → CrossValuationRestriction a b c x y z →
    a ^ x + b ^ y ≠ c ^ z

theorem original_producer (h : ExclusaoResidualInitialTransversal) :
    ATK.Termos.Beal.produtor := by
  change ATK.BealFermatDescent.ExclusaoResidualDescida
  apply ATK.BealFermatDescent.descida_iff_pairwise.mpr
  intro a b c x y z ha hb hc hx hy hz h3 h4 h1 h2 h5 hab hac hbc he
  obtain ⟨hP,hR⟩ := initial_restrictions_of_solution ha hb hc hx hy hz hab hac hbc he
  exact h a b c x y z ha hb hc hx hy hz h3 h4 h1 h2 h5 hab hac hbc hP hR he

theorem replay_original_fecha (h : ExclusaoResidualInitialTransversal) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer h)

#print axioms initial_restrictions_of_solution
#print axioms original_producer
#print axioms replay_original_fecha
end ATK.BealTransversalInitialConsumer
