import Mathlib
namespace ATK.NSScalarBarrier
theorem scalar_coefficients (y : ℝ) (hy : 0 ≤ y) :
    let z := (81 / 256 : ℝ) * y^3
    let s := (97 / 256 : ℝ) * y^3
    s - z = y^3 / 16 ∧ s^4 ≤ y^3 * z^3 := by
  dsimp
  constructor
  · ring
  · have h : 0 ≤ y^12 := pow_nonneg hy _
    nlinarith only [h]
theorem scalar_dispersion (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    (2/x)^2 ≤ (4+8*x)*(81/(32*x^3)) := by
  have h : 0 ≤ x := hx.le
  field_simp
  <;> nlinarith
theorem scalar_residual (x : ℝ) (hx : 0 < x) :
    (97/(32*x^3)-81/(32*x^3))/(2/x) = 1/(4*x^2) := by
  field_simp
  <;> ring
end ATK.NSScalarBarrier
#print axioms ATK.NSScalarBarrier.scalar_coefficients
#print axioms ATK.NSScalarBarrier.scalar_dispersion
#print axioms ATK.NSScalarBarrier.scalar_residual
