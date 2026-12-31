import ATK.BSDRegulatorPositive
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

open scoped BigOperators
open Matrix Finset Filter Topology ATK.BSDNorthcottMatrix ATK.BSDRegulatorPositive ATK.BSDInvariantes

namespace ATK.BSDGramPositiveDefinite

theorem quad_smul {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (a : ℝ) (x : Fin r → ℝ) :
    quad M (a • x) = a ^ 2 * quad M x := by
  unfold quad
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem quad_continuous {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : Continuous (quad M) := by
  unfold quad
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem real_quad_nonneg_of_integer {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ z : Fin r → ℤ, 0 ≤ quad M (fun i => (z i : ℝ))) (x : Fin r → ℝ) :
    0 ≤ quad M x := by
  let z : ℕ → Fin r → ℤ := fun n i => ⌊((n : ℝ) + 1) * x i⌋
  let y : ℕ → Fin r → ℝ := fun n i => (z n i : ℝ) / ((n : ℝ) + 1)
  have hy : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero_norm _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simp only [Real.norm_eq_abs, abs_abs]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := Int.floor_le (((n : ℝ) + 1) * x i)
    have h2 := Int.lt_floor_add_one (((n : ℝ) + 1) * x i)
    change |((z n i : ℝ) / ((n : ℝ) + 1)) - x i| ≤ 1 / ((n : ℝ) + 1)
    have he : (z n i : ℝ) / ((n : ℝ) + 1) - x i =
      ((z n i : ℝ) - ((n : ℝ) + 1) * x i) / ((n : ℝ) + 1) := by
      field_simp
    rw [he, abs_div, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact abs_le.mpr ⟨by change -1 ≤ (↑⌊((n : ℝ)+1)*x i⌋ : ℝ) - _; linarith,
      by change (↑⌊((n : ℝ)+1)*x i⌋ : ℝ) - _ ≤ 1; linarith⟩
  have hn : ∀ n, 0 ≤ quad M (y n) := by
    intro n
    have he : y n = (1 / ((n : ℝ)+1)) • (fun i => (z n i : ℝ)) := by
      funext i
      simp only [y, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, quad_smul]
    exact mul_nonneg (sq_nonneg _) (h _)
  exact ge_of_tendsto' ((quad_continuous M).continuousAt.tendsto.comp hy) hn

theorem gram_posDef {E : WeierstrassCurve ℚ} [E.IsElliptic] {r : ℕ}
    (P : Fin r → E.toAffine.Point) (hP : BaseLivre P) : (gram P).PosDef := by
  have hnonneg : ∀ x : Fin r → ℝ, 0 ≤ quad (gram P) x := by
    apply real_quad_nonneg_of_integer
    intro z
    rw [← height_eq_quad]
    exact alturaCanonica_nonneg _
  have hp : (gram P).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (gram_symm P)) (by
      intro x
      simpa [quad] using hnonneg x)
  exact hp.posDef_iff_det_ne_zero.mpr (gram_det_ne_zero P hP)

theorem gram_det_pos {E : WeierstrassCurve ℚ} [E.IsElliptic] {r : ℕ}
    (P : Fin r → E.toAffine.Point) (hP : BaseLivre P) :
    0 < (gram P).det := (gram_posDef P hP).det_pos

end ATK.BSDGramPositiveDefinite

#print axioms ATK.BSDGramPositiveDefinite.quad_smul
#print axioms ATK.BSDGramPositiveDefinite.quad_continuous
#print axioms ATK.BSDGramPositiveDefinite.real_quad_nonneg_of_integer
#print axioms ATK.BSDGramPositiveDefinite.gram_posDef
#print axioms ATK.BSDGramPositiveDefinite.gram_det_pos
