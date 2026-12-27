import ATK.CalorCosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real Complex MeasureTheory Set Filter Topology
namespace ATK.N5SubquadraticGrowth

/-- Sharp Young bound for y*u, using y^(3/2)=y*sqrt y. -/
theorem young_three_halves {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    y*u ≤ u^3/3 + 2/3*y*Real.sqrt y := by
  have hs := Real.sq_sqrt hy
  have h := mul_nonneg (sq_nonneg (u-Real.sqrt y))
    (show 0 ≤ u+2*Real.sqrt y by positivity)
  have hid : (u-Real.sqrt y)^2*(u+2*Real.sqrt y) =
      u^3 - 3*u*y + 2*y*Real.sqrt y := by
    calc
      _ = u^3 - 3*u*(Real.sqrt y)^2 + 2*(Real.sqrt y)^2*Real.sqrt y := by ring
      _ = _ := by rw [hs]
  rw [hid] at h
  linarith

/-- Exact quartic absorption of the cubic Young term. -/
theorem cubic_absorption {u : ℝ} (hu : 0 ≤ u) :
    u^3/3 ≤ u^4/4 + 1/12 := by
  have h := mul_nonneg (sq_nonneg (u-1))
    (show 0 ≤ 3*u^2+2*u+1 by positivity)
  have he : (u-1)^2*(3*u^2+2*u+1) = 3*u^4-4*u^3+1 := by ring
  rw [he] at h
  linarith

theorem quadratic_absorption (t u : ℝ) :
    t*u^2 ≤ u^4/4 + t^2 := by
  nlinarith [sq_nonneg (u^2/2-t)]

/-- The exact DBN theta-kernel exponent has a uniform subquadratic
envelope: the t-dependent constant is quadratic, the radius grows only
as 2/3*y^(3/2). No assumption about zeros is used. -/
theorem exponent_bound {t y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    u/2 - 3/2 * Real.exp (2*u) + t*u^2 + y*u ≤
      t^2 + 2/3*y*Real.sqrt y - u := by
  have h1 : 1+2*u ≤ Real.exp (2*u) := by linarith [Real.add_one_le_exp (2*u)]
  have hfour := Real.pow_div_factorial_le_exp (2*u) (by positivity) 4
  norm_num [Nat.factorial] at hfour
  have h4 : (2/3:ℝ)*u^4 ≤ Real.exp (2*u) := by nlinarith [hfour]
  have h12 : (3/4:ℝ)+(3/2:ℝ)*u+(1/2:ℝ)*u^4 ≤ (3/2:ℝ)*Real.exp (2*u) := by linarith
  have hq := quadratic_absorption t u
  have hc := cubic_absorption hu
  have hyu := young_three_halves hu hy
  linarith

/-- This envelope uses the original factor 160 and exponent from the
historical Phi_cota, but improves the growth in the spectral radius. -/
theorem weight_bound (Phi : ℝ → ℝ)
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160*Real.exp (u/2-3/2*Real.exp (2*u)))
    {t y u : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    |Real.exp (t*u^2)*Phi u| * Real.exp (y*u) ≤
      160*Real.exp (t^2+2/3*y*Real.sqrt y)*Real.exp (-u) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (t*u^2)*(160*Real.exp (u/2-3/2*Real.exp (2*u)))*Real.exp (y*u) := by
      gcongr
      exact hPhi u hu
    _ = 160*Real.exp (u/2-3/2*Real.exp (2*u)+t*u^2+y*u) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 160*Real.exp (t^2+2/3*y*Real.sqrt y-u) := by
      gcongr
      exact exponent_bound hy hu
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

end ATK.N5SubquadraticGrowth
#print axioms ATK.N5SubquadraticGrowth.young_three_halves
#print axioms ATK.N5SubquadraticGrowth.cubic_absorption
#print axioms ATK.N5SubquadraticGrowth.quadratic_absorption
#print axioms ATK.N5SubquadraticGrowth.exponent_bound
#print axioms ATK.N5SubquadraticGrowth.weight_bound
