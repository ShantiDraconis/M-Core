import Mathlib.SetTheory.Cardinal.NatCard
import ATK.BaseHasseCurva32
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

open Finset Polynomial WeierstrassCurve
namespace ATK.BSDEulerE32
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

#print axioms ATK.BSDEulerE32.hasse_pontos_full_odd_field
