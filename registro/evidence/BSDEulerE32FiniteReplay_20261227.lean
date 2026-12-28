import Mathlib.SetTheory.Cardinal.NatCard
import ATK.BaseHasseCurva32
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

open Finset Polynomial WeierstrassCurve
namespace ATK.BSDEulerE32
section Finito

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem car_ne_dois (h3 : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := fun h => by
  have := FiniteField.even_card_of_char_two h
  omega

theorem chi_menos_um (h3 : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one (car_ne_dois h3)]
  exact ZMod.χ₄_nat_three_mod_four h3

theorem soma_chi_zero (h3 : Fintype.card F % 4 = 3) :
    ∑ x : F, quadraticChar F (x ^ 3 - x) = 0 := by
  have hterm : ∀ x : F, quadraticChar F ((-x) ^ 3 - -x) = -quadraticChar F (x ^ 3 - x) := by
    intro x
    have : (-x) ^ 3 - -x = (-1) * (x ^ 3 - x) := by ring
    rw [this, map_mul, chi_menos_um h3, neg_one_mul]
  have h1 : ∑ x : F, quadraticChar F (x ^ 3 - x) = ∑ x : F, quadraticChar F ((-x) ^ 3 - -x) :=
    Fintype.sum_equiv (Equiv.neg F) _ _ (fun x => by simp only [Equiv.neg_apply, neg_neg])
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_neg_distrib] at h1
  linarith

theorem card_raizes (h3 : Fintype.card F % 4 = 3) (x : F) :
    ((univ.filter (fun y : F => y ^ 2 = x ^ 3 - x)).card : ℤ) = quadraticChar F (x ^ 3 - x) + 1 := by
  rw [← quadraticChar_card_sqrts (car_ne_dois h3) (x ^ 3 - x)]
  congr 2
  ext y
  simp

/-- `#{(x, y) ∈ F² : y² = x³ − x} = |F|` para `|F| ≡ 3 (mod 4)`. -/
theorem card_afim (h3 : Fintype.card F % 4 = 3) :
    ((univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) = Fintype.card F := by
  have hprod : (univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card =
      ∑ x : F, (univ.filter (fun y : F => y ^ 2 = x ^ 3 - x)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
  rw [hprod]
  push_cast
  rw [Finset.sum_congr rfl (fun x _ => card_raizes h3 x), Finset.sum_add_distrib, soma_chi_zero h3]
  simp

/-- **`#W(F) = |F| + 1`** para toda curva `y² = x³ − x` (coeficientes `0, 0, 0, −1, 0`) sobre `F`
com `|F| ≡ 3 (mod 4)`. -/
theorem card_pontos (W : WeierstrassCurve F) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3' : W.a₃ = 0) (h4 : W.a₄ = -1) (h6 : W.a₆ = 0)
    (h3 : Fintype.card F % 4 = 3) : Nat.card W.toAffine.Point = Fintype.card F + 1 := by
  have hS : {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      (univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)) :=
    Equiv.subtypeEquivRight (fun xy => by
      rw [Finset.mem_filter, Affine.equation_iff, h1, h2, h3', h4, h6]
      simp only [mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h)
  have hc : Nat.card W.toAffine.Point =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} + 1 := by
    rw [Nat.card_congr (Affine.pointEquiv W.toAffine)]
    exact Finite.card_option
  rw [hc, Nat.card_congr hS, Nat.card_eq_fintype_card, Fintype.card_coe]
  have := card_afim (F := F) h3
  omega

end Finito

section OddField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem hasse_pontos_full_odd_field (W : WeierstrassCurve F) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h4 : W.a₄ = -1) (h6 : W.a₆ = 0)
    (hchar : ringChar F ≠ 2) :
    ((Fintype.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))^2 ≤
      4 * (Fintype.card F : ℤ) := by
  have hS : {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      (univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)) :=
    Equiv.subtypeEquivRight (fun xy => by
      rw [Finset.mem_filter, Affine.equation_iff, h1, h2, h3, h4, h6]
      simp only [mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h)
  have hc : Nat.card W.toAffine.Point =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} + 1 := by
    rw [Nat.card_congr (Affine.pointEquiv W.toAffine)]
    exact Finite.card_option
  rw [hc, Nat.card_congr hS, Nat.card_eq_fintype_card, Fintype.card_coe]
  push_cast
  simpa only [add_comm] using ATK.BaseHasseCurva32.hasse_pontos (F := F) hchar

end OddField
end ATK.BSDEulerE32

#print axioms ATK.BSDEulerE32.car_ne_dois
#print axioms ATK.BSDEulerE32.chi_menos_um
#print axioms ATK.BSDEulerE32.soma_chi_zero
#print axioms ATK.BSDEulerE32.card_raizes
#print axioms ATK.BSDEulerE32.card_afim
#print axioms ATK.BSDEulerE32.card_pontos
#print axioms ATK.BSDEulerE32.hasse_pontos_full_odd_field

