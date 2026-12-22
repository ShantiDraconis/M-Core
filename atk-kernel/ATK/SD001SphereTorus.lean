import Mathlib
namespace SD001SphereTorus
def q (x y : ℝ) : ℝ := 1+x^2+y^2
noncomputable def X (x y : ℝ) : ℝ := 2*x/q x y
noncomputable def Y (x y : ℝ) : ℝ := 2*y/q x y
noncomputable def Z (x y : ℝ) : ℝ := (1-x^2-y^2)/q x y
theorem sphere (x y : ℝ) : X x y ^ 2 + Y x y ^ 2 + Z x y ^ 2 = 1 := by
  have h : q x y ≠ 0 := by unfold q; positivity
  unfold X Y Z
  field_simp
  <;> unfold q
  <;> ring
theorem north : X 0 0 = 0 ∧ Y 0 0 = 0 ∧ Z 0 0 = 1 := by norm_num [X,Y,Z,q]
theorem torus (u v : ℝ) : (Real.cos u * Real.cos v)^2 + (Real.cos u * Real.sin v)^2 + (Real.sin u * Real.cos v)^2 + (Real.sin u * Real.sin v)^2 = 1 := by
  calc
    _ = (Real.sin u ^ 2 + Real.cos u ^ 2) * (Real.sin v ^ 2 + Real.cos v ^ 2) := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]; norm_num
end SD001SphereTorus
#print axioms SD001SphereTorus.sphere
#print axioms SD001SphereTorus.north
#print axioms SD001SphereTorus.torus
