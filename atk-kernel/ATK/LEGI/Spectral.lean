import ATK.LEGI.Residual
-- Serve a: YM O8 (lacuna espectral pelas razões de dois átomos); sem baixa.
namespace ATK.LEGI
theorem two_atom_determinant (a b x y : ℝ) :
    (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 = a*b*(x-y)^2 := by ring

theorem two_atom_nonnegative (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 := by
  rw [two_atom_determinant]
  exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)

theorem spectral_ratio_bound (a b x y q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ q) (hy : y ≤ q) :
    a*x+b*y ≤ q*(a+b) := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy)]
end ATK.LEGI
