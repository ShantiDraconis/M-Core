import ATK.LEGI.ClosureGate
-- Serve a: resíduo composto e testemunha por resíduo nulo, para qualquer folha com defeito real; sem baixa.
namespace ATK.LEGI

/-- Independent local contraction factors compose without losing their product. -/
theorem composite_residual {X : Type*} (D : X → ℝ) (F G : X → X)
    (a b : ℝ) (ha : 0 ≤ a)
    (hF : ∀ x, D (F x) ≤ a * D x)
    (hG : ∀ x, D (G x) ≤ b * D x) (x : X) :
    D (F (G x)) ≤ (a * b) * D x := by
  calc
    D (F (G x)) ≤ a * D (G x) := hF _
    _ ≤ a * (b * D x) := mul_le_mul_of_nonneg_left (hG x) ha
    _ = (a * b) * D x := by ring

/-- Independent nonnegative residuals cannot conceal each other by cancellation. -/
theorem joint_residual_exact (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> linarith

/-- A residual witness must be transported through an independently supplied equivalence. -/
theorem witness_from_residual {X : Type*} (P : X → Prop) (D : X → ℝ)
    (faithful : ∀ x, P x ↔ D x = 0) (x : X)
    (hn : 0 ≤ D x) (h : ∀ ε : ℝ, 0 < ε → D x < ε) : P x :=
  (faithful x).mpr (residual_exact (D x) hn h)

end ATK.LEGI
