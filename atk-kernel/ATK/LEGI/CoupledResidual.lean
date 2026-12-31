import ATK.LEGI.ResidualSynthesis
-- Serve a: resíduos acoplados (BSD postos + Sha, NS escalas) com contração; sem baixa.
namespace ATK.LEGI

/-- Coupled residual estimates retain both cross terms. -/
theorem coupled_residual (x y u v a b c d : ℝ)
    (h₁ : u ≤ a*x+b*y) (h₂ : v ≤ c*x+d*y) :
    u+v ≤ (a+c)*x+(b+d)*y := by
  calc
    u+v ≤ (a*x+b*y)+(c*x+d*y) := add_le_add h₁ h₂
    _ = (a+c)*x+(b+d)*y := by ring

/-- Column bounds give a contraction for the integral nonnegative defect. -/
theorem coupled_contraction (x y u v a b c d q : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : u ≤ a*x+b*y) (h₂ : v ≤ c*x+d*y)
    (hc₁ : a+c ≤ q) (hc₂ : b+d ≤ q) :
    u+v ≤ q*(x+y) := by
  calc
    u+v ≤ (a+c)*x+(b+d)*y := coupled_residual x y u v a b c d h₁ h₂
    _ ≤ q*x+q*y := add_le_add (mul_le_mul_of_nonneg_right hc₁ hx)
      (mul_le_mul_of_nonneg_right hc₂ hy)
    _ = q*(x+y) := by ring

/-- Independent positive weights preserve the exact joint zero. -/
theorem weighted_residual_exact (x y p q : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) (hq : 0 < q)
    (h : p*x+q*y=0) : x=0 ∧ y=0 := by
  have hxy := joint_residual_exact (p*x) (q*y)
    (mul_nonneg hp.le hx) (mul_nonneg hq.le hy) h
  exact ⟨(mul_eq_zero.mp hxy.1).resolve_left (ne_of_gt hp),
    (mul_eq_zero.mp hxy.2).resolve_left (ne_of_gt hq)⟩

end ATK.LEGI
