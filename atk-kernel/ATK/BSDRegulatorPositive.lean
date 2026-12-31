import ATK.BSDNorthcottMatrix

open scoped BigOperators
open Matrix Finset ATK.LigacaoBSD ATK.BSDInvariantes ATK.BSDNorthcottMatrix

namespace ATK.BSDRegulatorPositive

variable {E : WeierstrassCurve ℚ}

noncomputable def leftHom [E.IsElliptic] (Q : E.toAffine.Point) : E.toAffine.Point →+ ℝ where
  toFun P := emparelhamento P Q
  map_zero' := by simp [emparelhamento, alturaCanonica_zero]
  map_add' P P' := emparelhamento_add_left P P' Q

theorem pair_zsmul_left [E.IsElliptic] (P Q : E.toAffine.Point) (a : ℤ) :
    emparelhamento (a • P) Q = (a : ℝ) * emparelhamento P Q := by
  change leftHom Q (a • P) = (a : ℝ) * leftHom Q P
  rw [map_zsmul, zsmul_eq_mul]

theorem pair_sum_left {r : ℕ} [E.IsElliptic] (P : Fin r → E.toAffine.Point)
    (z : Fin r → ℤ) (Q : E.toAffine.Point) :
    emparelhamento (∑ i, z i • P i) Q =
      ∑ i, (z i : ℝ) * emparelhamento (P i) Q := by
  change leftHom Q (∑ i, z i • P i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact pair_zsmul_left (P i) Q (z i)

noncomputable def pointOf {r : ℕ} (P : Fin r → E.toAffine.Point) (z : Fin r → ℤ) :
    E.toAffine.Point := ∑ i, z i • P i

noncomputable def gram {r : ℕ} (P : Fin r → E.toAffine.Point) :
    Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => emparelhamento (P i) (P j)

theorem gram_symm {r : ℕ} (P : Fin r → E.toAffine.Point) : (gram P).IsSymm := by
  ext i j
  exact emparelhamento_comm _ _

theorem height_eq_quad {r : ℕ} [E.IsElliptic] (P : Fin r → E.toAffine.Point)
    (z : Fin r → ℤ) :
    alturaCanonica (pointOf P z) = quad (gram P) (fun i => (z i : ℝ)) := by
  rw [← emparelhamento_self]
  unfold pointOf
  rw [pair_sum_left]
  unfold quad
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [emparelhamento_comm (P i), pair_sum_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [emparelhamento_comm (P j) (P i)]
  ring

theorem pointOf_injective {r : ℕ} (P : Fin r → E.toAffine.Point) (hP : BaseLivre P) :
    Function.Injective (pointOf P) := by
  classical
  intro z z' h
  let q : E.toAffine.Point →+ Livre E := QuotientAddGroup.mk' _
  have h' : ∑ i, z i • q (P i) = ∑ i, z' i • q (P i) := by
    have := congrArg q h
    simpa [pointOf, map_sum, map_zsmul] using this
  have h0 : ∑ i, (z i - z' i) • q (P i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact h'
  have hi := (Fintype.linearIndependent_iff.mp hP.1) (fun i => z i - z' i) h0
  exact funext fun i => sub_eq_zero.mp (hi i)

theorem canonicalHeight_sublevel_finite [E.IsElliptic] (C : ℝ) :
    {Q : E.toAffine.Point | alturaCanonica Q ≤ C}.Finite := by
  obtain ⟨D,hD⟩ := abs_alturaCanonica_sub_le (E := E)
  apply (WeierstrassCurve.Affine.finite_naiveHeight_le E.toAffine (C+D)).subset
  intro Q hQ
  change Q.naiveHeight ≤ C+D
  change alturaCanonica Q ≤ C at hQ
  have h := (abs_le.mp (hD Q)).1
  linarith

theorem gram_det_ne_zero {r : ℕ} [E.IsElliptic] (P : Fin r → E.toAffine.Point)
    (hP : BaseLivre P) : (gram P).det ≠ 0 := by
  apply det_ne_zero_of_finite_lattice_sublevel (gram P) (gram_symm P)
  intro C
  have hf := canonicalHeight_sublevel_finite (E := E) C
  have hi := pointOf_injective P hP
  apply (hf.preimage hi.injOn).subset
  intro z hz
  change alturaCanonica (pointOf P z) ≤ C
  rw [height_eq_quad]
  exact hz

/-- True Néron--Tate regulator is strictly positive for the exact Mathlib
elliptic curve over Q, every rank. Nondegeneracy follows from Northcott,
not from an assumed real positive-definite extension. -/
theorem regulador_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] : 0 < regulador E := by
  classical
  have h := ATK.BSDRegulatorLowRank.baseLivre_exists E
  unfold regulador reguladorN
  rw [dite_eq_left h]
  change 0 < |(gram h.choose).det|
  exact abs_pos.mpr (gram_det_ne_zero h.choose h.choose_spec)

end ATK.BSDRegulatorPositive

#print axioms ATK.BSDRegulatorPositive.pair_zsmul_left
#print axioms ATK.BSDRegulatorPositive.pair_sum_left
#print axioms ATK.BSDRegulatorPositive.gram_symm
#print axioms ATK.BSDRegulatorPositive.height_eq_quad
#print axioms ATK.BSDRegulatorPositive.pointOf_injective
#print axioms ATK.BSDRegulatorPositive.canonicalHeight_sublevel_finite
#print axioms ATK.BSDRegulatorPositive.gram_det_ne_zero
#print axioms ATK.BSDRegulatorPositive.regulador_pos
